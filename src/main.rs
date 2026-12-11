mod cli;
mod forge;
mod json;
mod network;
mod prove;
mod sat;
mod search;
mod verify;

use std::env;

fn main() {
    let args: Vec<String> = env::args().collect();
    if args.len() < 2 {
        cli::print_usage();
        return;
    }
    match args[1].as_str() {
        "surf" => cli::cmd_surf(&args),
        "cegis-surf" => cli::cmd_cegis_surf(&args),
        "super-sat" => cli::cmd_super_sat(&args),
        "prove-depth" => cli::cmd_prove_depth(&args),
        "xor-forge" => cli::cmd_xor_forge(&args),
        "stride-forge" => cli::cmd_stride_forge(&args),
        "dpx-forge" => cli::cmd_dpx_forge(&args),
        "dpx-build" => cli::cmd_dpx_build(&args),
        "construct" => cli::cmd_construct(&args),
        "stream-forge" => cli::cmd_stream_forge(&args),
        "tier-forge" => cli::cmd_tier_forge(&args),
        "window-forge" => cli::cmd_window_forge(&args),
        "crossbar-forge" => cli::cmd_crossbar_forge(&args),
        "pqc-build" => cli::cmd_pqc_build(&args),
        "periodic-forge" => cli::cmd_periodic_forge(&args),
        "emit" => cli::cmd_emit(&args),
        "xpollinate" => cli::cmd_xpollinate(&args),
        "export" => cli::cmd_export(&args),
        "verify" => cli::cmd_verify(&args),
        "-h" | "--help" | "help" => cli::print_usage(),
        other => {
            eprintln!("unknown subcommand: {other}\n");
            cli::print_usage();
            std::process::exit(1);
        }
    }
}
