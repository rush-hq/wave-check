//! Checks a certificate Wave returned with a verdict: `wave-check <bundle.json>`, or the bundle on standard input.

use std::io::Read;
use std::process::ExitCode;

fn main() -> ExitCode {
    let mut text = String::new();
    let read = match std::env::args().nth(1) {
        Some(path) => std::fs::read_to_string(&path).map(|t| text = t),
        None => std::io::stdin().read_to_string(&mut text).map(|_| ()),
    };
    if let Err(e) = read {
        eprintln!("cannot read the bundle: {e}");
        return ExitCode::from(2);
    }
    let bundle: serde_json::Value = match serde_json::from_str(&text) {
        Ok(v) => v,
        Err(e) => {
            eprintln!("the bundle is not JSON: {e}");
            return ExitCode::from(2);
        }
    };
    // A verdict carries a list of bundles; every one must check.
    let bundles = match &bundle["bundles"] {
        serde_json::Value::Array(list) => list.clone(),
        _ => vec![bundle],
    };
    if bundles.is_empty() {
        println!("INVALID: the verdict carries no bundles to check");
        return ExitCode::FAILURE;
    }
    for (k, b) in bundles.iter().enumerate() {
        match wave_check::bundle::check_bundle(b) {
            Ok(shown) => println!("bundle {}: valid: {shown}", k + 1),
            Err(e) => {
                println!("bundle {}: INVALID: {e}", k + 1);
                return ExitCode::FAILURE;
            }
        }
    }
    ExitCode::SUCCESS
}
