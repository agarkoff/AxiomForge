mod adapter;
mod common;
mod consumer;
mod publisher;

fn main() {
    let args: Vec<String> = std::env::args().collect();
    let mode = args.get(1).map(String::as_str).unwrap_or("");
    let result = match mode {
        "api" => adapter::run(),
        "publisher" => publisher::run(),
        "consumer" => consumer::run(),
        _ => Err("usage: deposit-platform <api|publisher|consumer>".into()),
    };
    if let Err(error) = result {
        eprintln!("error: {error}");
        std::process::exit(1);
    }
}
