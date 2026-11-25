/* Included in a scratch copy of fd_block_harness.c, just after execution of
   the initial block. Only the first bank comes from a fixture. Each later
   bank inherits its accounts, feature slots, stakes and rewards from its
   parent through Firedancer's production clone/prepare/finalize functions. */
if( getenv( "SVM_EPOCH_CHAIN_OUT" ) ) {
  FILE * trace = fopen( getenv( "SVM_EPOCH_CHAIN_OUT" ), "w" );
  FD_TEST( trace && is_committable );
  fd_bank_t * b = runner->bank;
  for( ulong i=0UL; i<4UL; i++ ) {
    fd_acc_t er = fd_accdb_read_one( runner->accdb, b->accdb_fork_id, fd_sysvar_epoch_rewards_id.uc );
    FD_TEST( er.data_len==81UL );
    fprintf( trace, "%lu %lu %lu %lu %u ", b->f.slot, b->f.block_height,
             b->f.capitalization, FD_LOAD( ulong, er.data+72 ), (uint)er.data[80] );
    fd_accdb_unread_one( runner->accdb, &er );
    for( uint j=0; j<32; j++ ) fprintf( trace, "%02x", b->f.bank_hash.uc[j] );
    fputc( '\n', trace );
    if( i==3UL ) break;
    fd_banks_mark_bank_frozen( b );
    fd_bank_t * c = fd_banks_new_bank( runner->banks, b->idx, 0L, 0 );
    FD_TEST( c && fd_banks_clone_from_parent( runner->banks, c->idx ) );
    c->f.slot = b->f.slot + (i==1UL ? 3UL : 1UL); /* skipped slots do not distribute extra partitions */
    c->progcache_fork_id = fd_progcache_attach_child( runner->progcache->join, b->progcache_fork_id );
    c->accdb_fork_id = fd_accdb_attach_child( runner->accdb, b->accdb_fork_id );
    c->parent_accdb_fork_id = b->accdb_fork_id;
    int boundary = 0;
    fd_runtime_block_execute_prepare( runner->banks, c, runner->accdb, runner->runtime_stack, NULL, &boundary );
    FD_TEST( boundary==(i==0UL && !getenv("SVM_RESUME_PARTITIONS")) );
    memset( c->f.poh.hash, (int)i+1, 32 );
    fd_runtime_block_execute_finalize( c, runner->accdb, NULL, NULL, 0, NULL );
    b = c;
  }
  FD_TEST( !fclose(trace) );
  _Exit(0);
}
