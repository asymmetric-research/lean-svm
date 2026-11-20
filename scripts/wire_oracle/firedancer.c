/* Read complete packets, not transaction prefixes. Report the signed bytes
   and required public keys even when signature verification rejects. */
#include "src/ballet/txn/fd_txn.h"
#include "src/ballet/ed25519/fd_ed25519.h"
#include <stdio.h>

static void hex( uchar const * p, ulong n ) {
  for( ulong i=0; i<n; i++ ) printf( "%02x", (uint)p[i] );
}

int main( int argc, char ** argv ) {
  for( int i=1; i<argc; i++ ) {
    uchar raw[FD_TXN_MTU+1];
    FILE * f = fopen( argv[i], "rb" );
    if( !f ) return 1;
    ulong n = fread( raw, 1, sizeof(raw), f );
    int err = ferror( f );
    fclose( f );
    if( err ) return 1;
    uchar desc[FD_TXN_MAX_SZ] __attribute__((aligned(_Alignof(fd_txn_t))));
    if( !fd_txn_parse_core( raw, n, desc, NULL, NULL ) ) {
      puts( "malformed" ); continue;
    }
    fd_txn_t const * tx = (fd_txn_t const *)desc;
    uchar const * msg = raw + tx->message_off;
    ulong msg_sz = fd_txn_msg_sz( tx, n );
    uchar const * keys = raw + tx->acct_addr_off;
    fd_sha512_t ctx[FD_TXN_SIG_MAX];
    fd_sha512_t * shas[FD_TXN_SIG_MAX];
    for( uint j=0; j<tx->signature_cnt; j++ ) shas[j] = &ctx[j];
    int rc = fd_ed25519_verify_batch_single_msg( msg, msg_sz, raw+tx->signature_off,
                                                 keys, shas, tx->signature_cnt );
    printf( "%s ", rc==FD_ED25519_SUCCESS ? "verified" : "signature" );
    hex( msg, msg_sz ); putchar( ' ' ); hex( keys, 32UL*tx->signature_cnt ); putchar( '\n' );
  }
  return 0;
}
