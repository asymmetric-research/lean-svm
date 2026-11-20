use agave_transaction_view::{
    sanitize::SanitizeConfig, transaction_view::SanitizedTransactionView,
};
use std::{env, fs, io};

fn main() -> io::Result<()> {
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
