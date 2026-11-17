/* Compile against the checkout passed to test_slot_limits.sh. Use the
   production lookup, tracker initialization and admission functions. */
#include <stdio.h>
#include <stdlib.h>
#include "src/util/fd_util.h"
/* Unexpected reference diagnostics are fatal; no Firedancer log runtime
   is needed for these valid schedules and initialized trackers. */
#undef FD_LOG_WARNING
#undef FD_LOG_ERR
#undef FD_LOG_CRIT
#define FD_LOG_WARNING(args) abort()
#define FD_LOG_ERR(args) abort()
#define FD_LOG_CRIT(args) abort()
#include "src/flamenco/runtime/sysvar/fd_sysvar_epoch_schedule.c"
#include "src/flamenco/runtime/fd_slot_params.c"
#include "src/flamenco/runtime/fd_cost_tracker.c"

int main(void) {
  void * mem = aligned_alloc(fd_cost_tracker_align(), fd_cost_tracker_footprint());
  if (!mem) return 1;
  fd_cost_tracker_t * tracker = fd_cost_tracker_join(fd_cost_tracker_new(mem, 0UL, 0UL));
  static fd_txn_out_t txn;
  ulong slots[] = {0, 31, 32, 63, 95, 96, 127, 128, 159, 224, 255, 256, 512, ULONG_MAX-1};
  ulong activations[] = {0, 31, 32, 95, 96, 127, 128, ULONG_MAX-1, ULONG_MAX};
  ulong durations[] = {400000000, 275000000, 150000000};
  for (int warmup=0; warmup<2; warmup++) {
    fd_epoch_schedule_t schedule;
    if (!fd_epoch_schedule_derive(&schedule, 128, 128, warmup)) abort();
    for (ulong mask=0; mask<16; mask++)
    for (ulong a=0; a<10; a++)
    for (ulong s=0; s<sizeof(slots)/sizeof(*slots); s++)
    for (ulong d=0; d<3; d++)
    for (ulong raised=0; raised<2; raised++) {
      fd_features_t features;
      memset(&features, 0xff, sizeof(features));
      ulong activation[4];
      for (ulong i=0; i<4; i++)
        activation[i] = (mask & (1UL<<i)) ? (a<9 ? activations[a] : i*40UL) : ULONG_MAX;
      features.reduce_slot_time_to_350ms = activation[0];
      features.reduce_slot_time_to_300ms = activation[1];
      features.reduce_slot_time_to_250ms = activation[2];
      features.reduce_slot_time_to_200ms = activation[3];
      features.raise_block_limits_to_100m = raised ? 0 : ULONG_MAX;
      fd_slot_params_t initial = FD_SLOT_PARAMS_400MS;
      initial.ns_per_slot = durations[d];
      fd_slot_params_t p = fd_slot_params_lookup(&initial, &features, &schedule, slots[s]);
      fd_cost_tracker_init(tracker, &features, &p, slots[s]);
      printf("%d %lu %lu %lu %lu %lu %lu %lu %lu %lu %lu %lu", warmup, slots[s], durations[d],
             activation[0], activation[1], activation[2], activation[3], raised,
             p.ns_per_slot, tracker->block_cost_limit, tracker->account_cost_limit, tracker->data_size_limit);
      /* Four constraints, each exactly at and one unit over its limit:
         block total, single transaction, allocated data, accumulated account. */
      for (int kind=0; kind<4; kind++)
      for (ulong over=0; over<2; over++) {
        fd_cost_tracker_init(tracker, &features, &p, slots[s]);
        txn.accounts.cnt = 0;
        txn.accounts.is_writable[0] = 0;
        memset(&txn.details.txn_cost, 0, sizeof(txn.details.txn_cost));
        ulong units = 1;
        ulong data = 0;
        if (kind==0) tracker->block_cost = tracker->block_cost_limit-1+over;
        if (kind==1) units = tracker->account_cost_limit+over;
        if (kind==2) {
          tracker->allocated_accounts_data_size = tracker->data_size_limit-1+over;
          data = 1;
        }
        if (kind==3) {
          txn.accounts.cnt = 1;
          txn.accounts.is_writable[0] = 1;
          txn.details.txn_cost.transaction.programs_execution_cost = (uint)(tracker->account_cost_limit-1+over);
          if (fd_cost_tracker_try_add_cost(tracker, &txn)) abort();
        }
        txn.details.txn_cost.transaction.programs_execution_cost = (uint)units;
        txn.details.txn_cost.transaction.allocated_accounts_data_size = data;
        printf(" %d", fd_cost_tracker_try_add_cost(tracker, &txn)==FD_COST_TRACKER_SUCCESS);
      }
      putchar('\n');
    }
  }
  free(mem);
  return 0;
}
