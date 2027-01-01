//! Small programs to measure speed. Each one returns a checksum; the inputs go through
//! `black_box` so that optimized native code computes nothing at compile time.
use std::hint::black_box as bb;

/// Arithmetic and `while` loop.
pub fn arith() -> u64 {
    let (n, mut i, mut s) = (bb(100_000u64), 0, 1u64);
    while i < n {
        s = (s ^ i).wrapping_mul(0x9E3779B97F4A7C15);
        i += 1;
    }
    s
}
/// Function calls.
pub fn calls() -> u64 {
    fn fib(n: u64) -> u64 {
        if n < 2 { n } else { fib(n - 1) + fib(n - 2) }
    }
    fib(bb(20))
}
/// `for` over a range.
pub fn range() -> u64 {
    let mut s = 0u64;
    for i in 0..bb(30_000u64) {
        s = s.wrapping_mul(31) ^ i;
    }
    s
}
/// Chain of iterators with closures.
pub fn iterators() -> u64 {
    (0..bb(20_000u64)).map(|x| x * 3).filter(|x| x % 2 == 0).fold(0, |a, x| a ^ x)
}
/// Usual iterators on slices.
pub fn slices() -> u64 {
    let v: Vec<u64> = (0..bb(5_000u64)).map(|x| x * 7 % 4096).collect();
    let (v, mut s) = (bb(&v[..]), 0);
    for (i, x) in v.iter().enumerate() {
        s += i as u64 ^ x;
    }
    for (a, b) in v.iter().zip(&v[1..]) {
        s ^= a + b;
    }
    s += v.windows(2).filter(|w| w[0] < w[1]).count() as u64;
    s + v.iter().position(|x| *x == 5_000).unwrap_or(1) as u64 + v.iter().max().unwrap()
}
/// Vectors filled by iterators.
pub fn collect() -> u64 {
    let v: Vec<u64> = (0..bb(5_000u64)).collect();
    let w: Vec<u64> = bb(&v).iter().map(|x| x * 3 + 1).collect();
    let even: Vec<u64> = bb(&w).iter().copied().filter(|x| x % 2 == 0).collect();
    even.len() as u64 + even[even.len() / 2]
}
/// Indexed accesses with bounds checks.
pub fn sieve() -> u64 {
    let mut a = [true; 10_000];
    let (n, mut i, mut c) = (bb(a.len()), 2, 0);
    while i < n {
        if a[i] {
            c += 1;
            let mut j = i * i;
            while j < n {
                a[j] = false;
                j += i;
            }
        }
        i += 1;
    }
    c
}
/// Floating-point computation on nested arrays.
pub fn matrix() -> u64 {
    let (a, mut r) = (bb([[1.5f64; 16]; 16]), [[0f64; 16]; 16]);
    let mut i = 0;
    while i < 16 {
        let mut j = 0;
        while j < 16 {
            let mut k = 0;
            while k < 16 {
                r[i][j] += a[i][k] * a[k][j];
                k += 1;
            }
            j += 1;
        }
        i += 1;
    }
    r[3][5].to_bits()
}
/// Allocation, `push` and traversal of a `Vec`.
pub fn vec() -> u64 {
    let mut v = Vec::new();
    for i in 0..bb(5_000u64) {
        v.push(i ^ 5);
    }
    v.iter().sum()
}
/// Sort of the standard library.
pub fn sort() -> u64 {
    let (mut v, mut x) = (Vec::with_capacity(1000), bb(7u64));
    for _ in 0..1000 {
        x = x.wrapping_mul(6364136223846793005).wrapping_add(1);
        v.push(x >> 33);
    }
    v.sort();
    v[10] ^ v[500]
}
/// Virtual calls and `Box`.
pub fn dynamic() -> u64 {
    trait Op {
        fn go(&self, x: u64) -> u64;
    }
    struct Add(u64);
    struct Xor(u64);
    impl Op for Add {
        fn go(&self, x: u64) -> u64 {
            x.wrapping_add(self.0)
        }
    }
    impl Op for Xor {
        fn go(&self, x: u64) -> u64 {
            x ^ self.0
        }
    }
    let ops: [Box<dyn Op>; 2] = [Box::new(Add(bb(7))), Box::new(Xor(bb(99)))];
    let (mut i, mut s) = (0, 1);
    while i < 20_000 {
        s = ops[i & 1].go(s);
        i += 1;
    }
    s
}
/// Splitting and parsing text.
pub fn text() -> u64 {
    let mut s = 0;
    for _ in 0..50 {
        s += bb("12,7,340,5,88,1234,9").split(',').map(|x| x.parse::<u64>().unwrap()).sum::<u64>();
    }
    s
}
/// Search for a byte with the vectors of `memchr`.
pub fn search() -> u64 {
    let mut a = [b'x'; 8192];
    let mut i = 60;
    while i < a.len() {
        a[i] = b'\n';
        i += 61;
    }
    memchr::memchr_iter(b'\n', bb(&a)).map(|i| i as u64).sum()
}

/// One box per iteration, freed at once.
pub fn alloc_box() -> u64 {
    let (n, mut i, mut s) = (bb(20_000u64), 0, 0u64);
    while i < n {
        let b = bb(Box::new(i));
        s ^= *b;
        i += 1;
    }
    s
}
/// Tree of boxes built, traversed, then dropped.
pub fn alloc_tree() -> u64 {
    struct Node {
        l: Option<Box<Node>>,
        r: Option<Box<Node>>,
        v: u64,
    }
    fn tree(d: u64) -> Option<Box<Node>> {
        if d == 0 { None } else { Some(Box::new(Node { l: tree(d - 1), r: tree(d - 1), v: d })) }
    }
    fn total(n: &Option<Box<Node>>) -> u64 {
        match n {
            None => 0,
            Some(n) => n.v + total(&n.l) + total(&n.r),
        }
    }
    total(&tree(bb(13)))
}
/// Short strings, freed at once.
pub fn alloc_text() -> u64 {
    let (n, mut i, mut s) = (bb(3_000u64), 0, 0u64);
    while i < n {
        let t = i.to_string();
        s += t.len() as u64;
        i += 1;
    }
    s
}
/// Small vectors kept, then freed together.
pub fn alloc_vecs() -> u64 {
    let (n, mut i, mut v) = (bb(5_000u64), 0, Vec::new());
    while i < n {
        let mut w = Vec::with_capacity(4);
        w.push(i);
        v.push(w);
        i += 1;
    }
    v.iter().map(|w: &Vec<u64>| w[0]).sum()
}

macro_rules! all { ($($n:ident)*) => { pub const ALL: &[(&str, fn() -> u64)] = &[$((stringify!($n), $n)),*]; } }
all! { arith calls range iterators slices collect sieve matrix vec sort dynamic text search alloc_box alloc_tree alloc_text alloc_vecs }
