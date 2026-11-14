/* fd_vm_oracle runs sBPF programs through Firedancer's verifier and
   interpreter and prints the observable result.  It is the reference
   side of the differential test in Svm/Harness/VmDiff.lean.

   stdin, one case per line (all numbers hex):

     <sbpf_version> <cu> <heap_max> <text_cnt> <word>... <r0>..<r11> <input hex | ->

   stdout, one line per case:

     vfy
     fault <cu>
     ok <cu> <r0>..<r10> <input hex | ->

   The VM is set up like src/flamenco/vm/test_vm_instr.c: text doubles
   as rodata, one writable input region, no syscalls.  For sBPF v0-v2
   every pc is a registered call destination. */

#define _GNU_SOURCE
#include "flamenco/vm/fd_vm.h"
#include "flamenco/vm/fd_vm_base.h"
#include "flamenco/vm/fd_vm_private.h"
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#define TEXT_MAX  (4096UL)
#define INPUT_MAX (65536UL)

static ulong  text[ TEXT_MAX ];
static uchar  input[ INPUT_MAX ];
static fd_vm_t _vm[1];

static int
hexval( int c ) {
  if( c>='0' && c<='9' ) return c-'0';
  if( c>='a' && c<='f' ) return c-'a'+10;
  return -1;
}

int
main( int     argc,
      char ** argv ) {
  fd_boot( &argc, &argv );
  fd_log_level_stderr_set( 4 );

  fd_vm_t * vm = fd_vm_join( fd_vm_new( _vm ) );
  FD_TEST( vm );

  void * calldests_mem = aligned_alloc( fd_sbpf_calldests_align(), fd_sbpf_calldests_footprint( TEXT_MAX ) );
  void * syscalls_mem  = aligned_alloc( fd_sbpf_syscalls_align(),  fd_sbpf_syscalls_footprint() );
  FD_TEST( calldests_mem && syscalls_mem );

  char * line = NULL;
  size_t cap  = 0UL;
  while( getline( &line, &cap, stdin )>0 ) {
    char * p = line;
    ulong sbpf_version = strtoul( p, &p, 16 );
    ulong cu           = strtoul( p, &p, 16 );
    ulong heap_max     = strtoul( p, &p, 16 );
    ulong text_cnt     = strtoul( p, &p, 16 );
    FD_TEST( text_cnt && text_cnt<=TEXT_MAX );
    for( ulong i=0UL; i<text_cnt; i++ ) text[i] = strtoul( p, &p, 16 );
    ulong reg[12];
    for( ulong i=0UL; i<12UL; i++ ) reg[i] = strtoul( p, &p, 16 );
    while( *p==' ' ) p++;
    ulong input_sz = 0UL;
    if( *p!='-' ) {
      while( hexval( p[0] )>=0 && hexval( p[1] )>=0 ) {
        FD_TEST( input_sz<INPUT_MAX );
        input[ input_sz++ ] = (uchar)( (hexval( p[0] )<<4) | hexval( p[1] ) );
        p += 2;
      }
    }

    fd_vm_input_region_t region[1] = {{
      .vaddr_offset           = 0UL,
      .haddr                  = (ulong)input,
      .region_sz              = (uint)input_sz,
      .address_space_reserved = input_sz,
      .is_writable            = 1U,
    }};

    fd_sbpf_calldests_t * calldests = NULL;
    if( !fd_sbpf_enable_stricter_elf_headers_enabled( sbpf_version ) ) {
      calldests = fd_sbpf_calldests_join( fd_sbpf_calldests_new( calldests_mem, text_cnt ) );
      for( ulong i=0UL; i<text_cnt; i++ ) fd_sbpf_calldests_insert( calldests, i );
    }
    fd_sbpf_syscalls_t * syscalls = fd_sbpf_syscalls_join( fd_sbpf_syscalls_new( syscalls_mem ) );

    FD_TEST( fd_vm_init( vm, NULL, heap_max, cu, (uchar const *)text, text_cnt*8UL, text, text_cnt,
                         0UL, text_cnt*8UL, 0UL, calldests, sbpf_version, syscalls, NULL, NULL,
                         region, 1U, NULL, 0, 0, 0, 0, 0, 0UL ) );
    for( ulong i=0UL; i<12UL; i++ ) vm->reg[i] = reg[i];

    if( fd_vm_validate( vm )!=FD_VM_SUCCESS ) {
      puts( "vfy" );
    } else if( fd_vm_exec_notrace( vm )!=FD_VM_SUCCESS ) {
      printf( "fault %lx\n", vm->cu );
    } else {
      printf( "ok %lx", vm->cu );
      for( ulong i=0UL; i<11UL; i++ ) printf( " %lx", vm->reg[i] );
      if( !input_sz ) fputs( " -", stdout );
      else {
        putchar( ' ' );
        for( ulong i=0UL; i<input_sz; i++ ) printf( "%02x", input[i] );
      }
      putchar( '\n' );
    }
  }
  free( line );
  fflush( stdout );
  fd_halt();
  return 0;
}
