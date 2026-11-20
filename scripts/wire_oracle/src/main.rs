use agave_transaction_view::{
    sanitize::SanitizeConfig, transaction_view::SanitizedTransactionView,
};
use std::{env, fs, io};

fn main() -> io::Result<()> {
    // The validator's limits for this crate version: Agave 4.3.0's
    // `runtime-transaction/src/sanitize_config.rs` builds them from
    // MIN_HEAP_FRAME_BYTES, MAX_HEAP_FRAME_BYTES, MAX_INSTRUCTION_TRACE_LENGTH
    // and MAX_ACCOUNTS_PER_INSTRUCTION. Re-check them when the pin moves.
    let cfg = SanitizeConfig {
        min_requested_heap_size: 32 * 1024,
        max_requested_heap_size: 256 * 1024,
        max_instructions: 64,
        max_accounts_per_instruction: 255,
    };
    for file in env::args_os().skip(1) {
        let packet = fs::read(file)?;
        let Ok(tx) = SanitizedTransactionView::try_new_sanitized(packet.as_slice(), &cfg) else {
            println!("malformed");
            continue;
        };
        let msg = tx.message_data();
        let keys = &tx.static_account_keys()[..tx.signatures().len()];
        // The same strict check as the validator's packet sigverify
        // (`perf/src/sigverify.rs`). SIMD-0376 will move `verify` to ZIP-215
        // rules; the oracle then follows whatever the pinned crate does.
        let ok = tx
            .signatures()
            .iter()
            .zip(keys)
            .all(|(s, k)| s.verify(k.as_ref(), msg));
        print!("{} ", if ok { "verified" } else { "signature" });
        for b in msg {
            print!("{b:02x}");
        }
        print!(" ");
        for k in keys {
            for b in k.as_ref() {
                print!("{b:02x}");
            }
        }
        println!();
    }
    Ok(())
}
