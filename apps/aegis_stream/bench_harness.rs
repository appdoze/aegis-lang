// Real Native Benchmark & Verification Harness for AegisStream
// Links Aegis-compiled `stream_core_gen.rs` side-by-side against:
//   1. Idiomatic Safe Rust (standard `samples[i]` indexing, the way humans & AI write Rust)
//   2. Rust Iterator Idioms (where applicable)
// Compiled with `rustc -O` for an honest, apples-to-apples native measurement!

#[path = "../../target/aegis_stream_out/generated.rs"]
mod aegis_core;

mod safe_rust_ref {
    #[inline(never)]
    pub fn scan_spike_count(samples: &[i64], threshold: i64) -> i64 {
        let n = samples.len();
        if n < 2 {
            return 0;
        }
        let mut i = 1usize;
        let mut spikes = 0i64;
        while i < n {
            let prev = samples[i - 1];
            let curr = samples[i];
            let delta = curr - prev;
            if delta >= threshold || delta <= -threshold {
                spikes += 1;
            }
            i += 1;
        }
        spikes
    }

    #[inline(never)]
    pub fn rolling_window4_checksum(samples: &[i64]) -> i64 {
        let n = samples.len();
        let mut acc = 0i64;
        let mut i = 0usize;
        while i + 3 < n {
            let w = samples[i] + samples[i + 1] * 2 + samples[i + 2] * 3 + samples[i + 3] * 4;
            acc = acc.wrapping_add(w);
            i += 1;
        }
        acc
    }

    #[inline(never)]
    pub fn symmetric_pair_diff(samples: &[i64]) -> i64 {
        let n = samples.len();
        if n < 2 {
            return 0;
        }
        let mut lo_i = 0usize;
        let mut hi_i = n - 1;
        let mut acc = 0i64;
        while lo_i < hi_i {
            let diff = samples[hi_i] - samples[lo_i];
            acc = acc.wrapping_add(diff);
            lo_i += 1;
            hi_i -= 1;
        }
        acc
    }

    #[inline(never)]
    pub fn clamped_sum(samples: &[i64], lo: i64, hi: i64) -> i64 {
        let n = samples.len();
        let mut i = 0usize;
        let mut total = 0i64;
        while i < n {
            let v = samples[i];
            let clamped = if v < lo {
                lo
            } else if v > hi {
                hi
            } else {
                v
            };
            total = total.wrapping_add(clamped);
            i += 1;
        }
        total
    }
}

use std::hint::black_box;
use std::time::Instant;

fn bench_median_ms<F: FnMut() -> i64>(mut f: F, warmup: usize, runs: usize) -> (f64, i64) {
    let mut last = 0;
    for _ in 0..warmup {
        last = black_box(f());
    }
    let mut times = Vec::with_capacity(runs);
    for _ in 0..runs {
        let t0 = Instant::now();
        last = black_box(f());
        times.push(t0.elapsed().as_secs_f64() * 1000.0);
    }
    times.sort_by(|a, b| a.partial_cmp(b).unwrap());
    (times[runs / 2], last)
}

fn main() {
    const N: usize = 20_000_000; // 20 million i64 samples (~160 MB)
    const WARMUP: usize = 2;
    const RUNS: usize = 7;

    println!("=== AegisStream Native Benchmark (N = {} samples, ~{} MB, rustc -O) ===", N, (N * 8) / (1024 * 1024));

    // Deterministic synthetic telemetry stream (small values so i64 never overflows in either version)
    let mut samples = Vec::with_capacity(N);
    let mut state: u64 = 0x1234_5678_9abc_def0;
    for _ in 0..N {
        state = state.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
        let val = ((state >> 33) % 2001) as i64 - 1000; // [-1000, 1000]
        samples.push(val);
    }
    let slice: &[i64] = &samples;

    // 1. scan_spike_count
    let (t_rust_1, r_rust_1) = bench_median_ms(|| safe_rust_ref::scan_spike_count(black_box(slice), black_box(750)), WARMUP, RUNS);
    let (t_aegis_1, r_aegis_1) = bench_median_ms(|| aegis_core::scan_spike_count(black_box(slice), black_box(750)), WARMUP, RUNS);
    assert_eq!(r_rust_1, r_aegis_1, "scan_spike_count mismatch!");

    // 2. rolling_window4_checksum
    let (t_rust_2, r_rust_2) = bench_median_ms(|| safe_rust_ref::rolling_window4_checksum(black_box(slice)), WARMUP, RUNS);
    let (t_aegis_2, r_aegis_2) = bench_median_ms(|| aegis_core::rolling_window4_checksum(black_box(slice)), WARMUP, RUNS);
    assert_eq!(r_rust_2, r_aegis_2, "rolling_window4_checksum mismatch!");

    // 3. symmetric_pair_diff
    let (t_rust_3, r_rust_3) = bench_median_ms(|| safe_rust_ref::symmetric_pair_diff(black_box(slice)), WARMUP, RUNS);
    let (t_aegis_3, r_aegis_3) = bench_median_ms(|| aegis_core::symmetric_pair_diff(black_box(slice)), WARMUP, RUNS);
    assert_eq!(r_rust_3, r_aegis_3, "symmetric_pair_diff mismatch!");

    // 4. clamped_sum
    let (t_rust_4, r_rust_4) = bench_median_ms(|| safe_rust_ref::clamped_sum(black_box(slice), black_box(-500), black_box(500)), WARMUP, RUNS);
    let (t_aegis_4, r_aegis_4) = bench_median_ms(|| aegis_core::clamped_sum(black_box(slice), black_box(-500), black_box(500)), WARMUP, RUNS);
    assert_eq!(r_rust_4, r_aegis_4, "clamped_sum mismatch!");

    let rows = [
        ("scan_spike_count (2 idx/iter)", t_rust_1, t_aegis_1, r_aegis_1),
        ("rolling_window4_checksum (4 idx/iter)", t_rust_2, t_aegis_2, r_aegis_2),
        ("symmetric_pair_diff (2-ptr lo/hi)", t_rust_3, t_aegis_3, r_aegis_3),
        ("clamped_sum (arena + branchy clamp)", t_rust_4, t_aegis_4, r_aegis_4),
    ];

    println!("\n{:<38} | {:>11} | {:>11} | {:>9} | {:>12}", "Kernel", "Safe Rust", "Aegis", "Speedup", "Throughput");
    println!("{}", "-".repeat(92));
    for (name, tr, ta, out) in rows {
        let speedup = tr / ta;
        let gbps = ((N * 8) as f64 / (1024.0 * 1024.0 * 1024.0)) / (ta / 1000.0);
        println!(
            "{:<38} | {:>8.2} ms | {:>8.2} ms | {:>8.2}x | {:>7.2} GB/s  (out={})",
            name, tr, ta, speedup, gbps, out
        );
    }

    // Verify lifetime-free view function
    let route = aegis_core::alert_route("pagerduty://sev1", "slack://ops");
    assert_eq!(route, "pagerduty://sev1");
    let route2 = aegis_core::alert_route("", "slack://ops");
    assert_eq!(route2, "slack://ops");
    println!("\nAll 4 kernels produced BIT-IDENTICAL outputs to Safe Rust; view routing OK.");
}
