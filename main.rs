use rand::Rng;
use std::cmp::min;
use std::iter::Filter;
use std::time::Instant;
use std::io;
use rand::RngExt;
use std::panic;
use std::sync::atomic::{AtomicUsize, Ordering};
use rustc_hash::{FxHashMap, FxHasher};
use std::cell::RefCell;
use std::hash::{Hash, Hasher};
use std::io::Write;
use std::sync::OnceLock;
use memmap2::Mmap;

const BLOOM_SIZE_BITS: usize = 12_230_000*16; // if k = 5, m = 12.23*10^6
const BLOOM_SIZE_U64: usize = (BLOOM_SIZE_BITS / 64) + 1;

struct CustomBloomFilter {
    bits: Box<[u64]>,
}


impl CustomBloomFilter {
    fn new() -> Self 
    {
        Self 
        {
            bits: vec![0; BLOOM_SIZE_U64].into_boxed_slice(),
        }
    }

    fn insert(&mut self, cube: &Cube) {
        let indices = bloom_hash_index(*cube);
        self.set_bit((indices.0.unsigned_abs() as usize) % BLOOM_SIZE_BITS);
        self.set_bit((indices.1.unsigned_abs() as usize) % BLOOM_SIZE_BITS);
        self.set_bit((indices.2.unsigned_abs() as usize) % BLOOM_SIZE_BITS);
        self.set_bit((indices.3.unsigned_abs() as usize) % BLOOM_SIZE_BITS);
        self.set_bit((indices.4.unsigned_abs() as usize) % BLOOM_SIZE_BITS);
    }

    fn contains(&self, cube: &Cube) -> bool {
        let indices = bloom_hash_index(*cube);
        self.get_bit((indices.0.unsigned_abs() as usize) % BLOOM_SIZE_BITS) &&
        self.get_bit((indices.1.unsigned_abs() as usize) % BLOOM_SIZE_BITS) &&
        self.get_bit((indices.2.unsigned_abs() as usize) % BLOOM_SIZE_BITS) &&
        self.get_bit((indices.3.unsigned_abs() as usize) % BLOOM_SIZE_BITS) &&
        self.get_bit((indices.4.unsigned_abs() as usize) % BLOOM_SIZE_BITS)
    }

    fn set_bit(&mut self, idx: usize) {
        self.bits[idx / 64] |= 1 << (idx % 64);
    }

    fn get_bit(&self, idx: usize) -> bool {
        (self.bits[idx / 64] & (1 << (idx % 64))) != 0
    }
    fn get_ones(&mut self) -> u64
    {

        let mut count:u64 = 0;
        for idx in 0..BLOOM_SIZE_U64
        {
            while(self.bits[idx]!=0)
            {
                self.bits[idx]=self.bits[idx]&(self.bits[idx]-1);
                count+=1;
            }
        }
        return count;
    }
}

thread_local! 
{
    static FILTER: RefCell<CustomBloomFilter> = RefCell::new(CustomBloomFilter::new());
    // Hash table of cube states reachable in last N moves from solved — used to detect "near solved"
    static END_TABLE: RefCell<FxHashMap<u64, ()>> = RefCell::new(FxHashMap::default());
}

//use std::hash::{Hash, Hasher};
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Color 
{
    Red=1,
    Blue=2,
    Green=3,
    Yellow=4,
    Orange=5,
    White=6,
}
static CALL_COUNT: AtomicUsize = AtomicUsize::new(0);

type Face = [[Color; 3]; 3];

type Cube = [Face; 6];
#[derive(Eq, PartialEq)]
struct cube_struct
{
    cube_value:Cube
}

impl Hash for cube_struct
{
    fn hash<H: Hasher>(&self, state: &mut H)
    {
        let h = cube_hash(self.cube_value, 0);
        state.write_u64(h);
    }
}
/*fn hash_cube()//no clue when i should use it 
{

}*/
//if k =5 m =12.23*10^6=1.53MB then false positive 10^-7   

const solved_cube:[[[Color; 3]; 3]; 6]=
[
    [[Color::White; 3]; 3], // Up
    [[Color::Yellow; 3]; 3], // Down
    [[Color::Orange; 3]; 3], // Left
    [[Color::Red; 3]; 3], // Right
    [[Color::Green; 3]; 3], // Front
    [[Color::Blue; 3]; 3], // Back
];

fn print_face(face: &Face) 
{
    for r in 0..3 
    {
        for c in 0..3
        {
            print!("{:?} ", face[r][c]);
        }
        println!();
    }
}

fn print_cube(cube: &Cube) 
{
    for i in 0..6 {
        println!("Face {}", i);
        print_face(&cube[i]);
        println!();
    }
}

fn rotate_face_clockwise(face: &mut Face) 
{
    let old = *face;

    for r in 0..3 
    {
        for c in 0..3 
        {
            face[c][2 - r] = old[r][c];
        }
    }
}

fn move_front(cube: &Cube) -> Cube
{
    let mut ret = *cube;
    rotate_face_clockwise(&mut ret[4]);

    let mut tmp = [ret[0][2][0], ret[0][2][1], ret[0][2][2]];

    for i in 0..3 
    {
        ret[0][2][i] = ret[2][2 - i][2];
    }

    for i in 0..3 
    {
        ret[2][i][2] = ret[1][0][i];
    }

    for i in 0..3 
    {
        ret[1][0][i] = ret[3][2 - i][0];
    }

    for i in 0..3 
    {
        ret[3][i][0] = tmp[i];
    }
    return ret;
}

fn move_up(cube: &Cube) -> Cube
{
    let mut ret = *cube;
    rotate_face_clockwise(&mut ret[0]);

    let mut tmp = ret[4][0];

    ret[4][0] = ret[3][0];
    ret[3][0] = ret[5][0];
    ret[5][0] = ret[2][0];
    ret[2][0] = tmp;
    return ret;
}

fn move_right(cube: &Cube) -> Cube
{
    let mut ret = *cube;
    rotate_face_clockwise(&mut ret[3]);

    let mut tmp = [ret[0][0][2], ret[0][1][2], ret[0][2][2]];

    for i in 0..3 {
        ret[0][i][2] = ret[4][i][2];
    }

    for i in 0..3 {
        ret[4][i][2] = ret[1][i][2];
    }

    for i in 0..3 {
        ret[1][i][2] = ret[5][2 - i][0];
    }

    for i in 0..3 {
        ret[5][i][0] = tmp[2 - i];
    }
    return ret;
}
//fn max_arr(colors:[u8;6]) -> u8//make it using V and T to practice
//{
//}
fn swap_huristics(cube: &Cube) -> usize
{
    let mut count = [[0usize; 6]; 6];

    // count occurrences
    for g in 0..6 
    {
        for i in 0..3 
        {
            for j in 0..3 
            {
                let v = cube[g][i][j] as usize - 1;
                count[g][v] += 1;
            }
        }
    }

    let mut swaps = 0;

    // resolve direct swaps
    for i in 0..6 {
        for j in (i + 1)..6 
        {
            let s = count[i][j].min(count[j][i]);
            swaps += s;

            count[i][j] -= s;
            count[j][i] -= s;
        }
    }

    // remaining misplaced
    let mut remaining = 0;

    for i in 0..6 {
        for j in 0..6 {
            if i != j {
                remaining += count[i][j];
            }
        }
    }

    return swaps + 2 * remaining / 3;
}
// Fast non-cryptographic hash using FxHasher (trusted data, no need for SipHash)
fn cube_hash(cube: Cube, seed: u64) -> u64
{
    let mut hasher = FxHasher::default();
    // Mix the seed so each of k=5 calls diverges
    hasher.write_u64(seed.wrapping_mul(0x9e3779b97f4a7c15));
    for side in 0..6
    {
        for row in 0..3
        {
            for col in 0..3
            {
                hasher.write_u8(cube[side][row][col] as u8);
            }
        }
    }
    hasher.finish()
}
fn bloom_hash_index(cube:Cube) ->(i64,i64,i64,i64,i64)
{
    return (
        cube_hash(cube, 1) as i64,
        cube_hash(cube, 2) as i64,
        cube_hash(cube, 3) as i64,
        cube_hash(cube, 4) as i64,
        cube_hash(cube, 5) as i64,
    )
}
fn huristics(cube: &Cube) -> usize
{
    CALL_COUNT.fetch_add(1, Ordering::SeqCst);
    if (CALL_COUNT.fetch_add(1, Ordering::SeqCst) + 1) % 1_000_000 == 0 
    {
        println!("{:?}",CALL_COUNT);
        print_cube(&cube);
        //print!("{}",FILTER.with(|f| f.borrow_mut().get_ones()));
    }
    
    if (*cube == solved_cube)
    {
        return 0;
    }
    let front_cube =&move_front(cube);
    let right_move = &move_right(cube);
    let up_move = &move_up(cube);
    
    if swap_huristics(front_cube) > swap_huristics(right_move) &&
        swap_huristics(front_cube) > swap_huristics(up_move) &&
        !FILTER.with(|f| f.borrow().contains(front_cube))
    {
        FILTER.with(|f| f.borrow_mut().insert(front_cube));
        return swap_huristics(front_cube) + huristics(front_cube);
    }

    if swap_huristics(right_move) > swap_huristics(front_cube) &&
        swap_huristics(right_move) > swap_huristics(up_move) &&
        !FILTER.with(|f| f.borrow().contains(right_move))
    {
        FILTER.with(|f| f.borrow_mut().insert(right_move));
        return swap_huristics(right_move) + huristics(right_move);
    }
    FILTER.with(|f| f.borrow_mut().insert(up_move));
    return swap_huristics(up_move) + huristics(up_move);
}
fn random_cube()->Cube
{
    let mut rng_cube:Cube = solved_cube;  
    let mut rng = rand::rng();

    for _ in 0..1000
    {
        let n: u8 = rng.random_range(0..=2);

        match n
        {
            0 =>rng_cube = move_right(&rng_cube),
            1 =>rng_cube =move_up(&rng_cube),
            _ =>rng_cube = move_front(&rng_cube),

        };
    }
    return rng_cube;
}
// Populates END_TABLE with all cube states reachable from `cube` within `depth` moves
fn hash_end_populate(cube: &Cube, depth: u8)
{
    let key = cube_hash(*cube, 0);
    // Insert; if already present, this branch is already fully explored
    let already_seen = END_TABLE.with(|t| t.borrow_mut().insert(key, ()).is_some());
    if depth == 0 || already_seen
    {
        return;
    }
    hash_end_populate(&move_front(cube), depth - 1);
    hash_end_populate(&move_right(cube), depth - 1);
    hash_end_populate(&move_up(cube), depth - 1);
}

// Global read-only mmap of the sorted end-table file.
// Loaded once at startup; lookups use binary search — O(log n), no full RAM load.
static END_TABLE_MMAP: OnceLock<Mmap> = OnceLock::new();

const END_TABLE_FILE: &str = "end_table.bin";

// Save END_TABLE to a SORTED binary file (sorted so binary search works on lookup)
fn save_end_table()
{
    END_TABLE.with(|t|
    {
        let table = t.borrow();
        let mut keys: Vec<u64> = table.keys().copied().collect();
        keys.sort_unstable(); // must be sorted for binary search
        let mut file = std::fs::File::create(END_TABLE_FILE)
            .expect("Cannot create end_table.bin");
        let mut buf = Vec::with_capacity(keys.len() * 8);
        for key in &keys
        {
            buf.extend_from_slice(&key.to_le_bytes());
        }
        file.write_all(&buf).expect("Cannot write end_table.bin");
    });
}

// Mmap the sorted binary file. Returns false if file doesn't exist yet.
fn load_end_table() -> bool
{
    let file = match std::fs::File::open(END_TABLE_FILE)
    {
        Ok(f) => f,
        Err(_) => return false,
    };
    if file.metadata().map(|m| m.len()).unwrap_or(0) == 0 { return false; }
    // SAFETY: we only read from this mmap, and the file is not modified while open
    let mmap = unsafe { Mmap::map(&file).expect("Cannot mmap end_table.bin") };
    if mmap.len() % 8 != 0 { return false; }
    END_TABLE_MMAP.set(mmap).ok();
    true
}

// Binary search over the mmap (O(log n) page faults, no full RAM load)
fn mmap_contains(key: u64) -> bool
{
    if let Some(mmap) = END_TABLE_MMAP.get()
    {
        let n = mmap.len() / 8;
        let mut lo = 0usize;
        let mut hi = n;
        while lo < hi
        {
            let mid = lo + (hi - lo) / 2;
            let bytes: [u8; 8] = mmap[mid * 8..mid * 8 + 8].try_into().unwrap();
            let val = u64::from_le_bytes(bytes);
            match val.cmp(&key)
            {
                std::cmp::Ordering::Equal   => return true,
                std::cmp::Ordering::Less    => lo = mid + 1,
                std::cmp::Ordering::Greater => hi = mid,
            }
        }
        return false;
    }
    // Fallback: in-memory table (used during population phase)
    END_TABLE.with(|t| t.borrow().contains_key(&key))
}

// Returns true if cube is in the end-game table
fn hash_end(cube: &Cube) -> bool
{
    mmap_contains(cube_hash(*cube, 0))
}

macro_rules! generate_5_moves {
    ($moves:expr) => {{
        let mut combos: Vec<Box<dyn Fn(&Cube) -> Cube>> = Vec::new();
        for &m1 in &$moves {
            for &m2 in &$moves {
                for &m3 in &$moves {
                    for &m4 in &$moves {
                        for &m5 in &$moves {
                            combos.push(Box::new(move |c: &Cube| m5(&m4(&m3(&m2(&m1(c)))))));
                        }
                    }
                }
            }
        }
        combos
    }};
}

fn get_unique_5_moves() -> Vec<Box<dyn Fn(&Cube) -> Cube>> {
    let basis: [fn(&Cube) -> Cube; 3] = [move_front, move_up, move_right];
    let combos = generate_5_moves!(basis);
    
    let mut unique_states = Vec::new();
    let mut unique_funcs = Vec::new();
    
    for f in combos {
        let res = f(&solved_cube);
        let mut found = false;
        for state in &unique_states {
            if *state == res {
                found = true;
                break;
            }
        }
        if !found {
            unique_states.push(res);
            unique_funcs.push(f);
        }
    }
    unique_funcs
}

fn main() 
{
    // Try loading the end-game table from disk; build and save it if not present
    println!("start running ");
    let now = Instant::now();
    if load_end_table()
    {
        let n = END_TABLE_MMAP.get().map(|m| m.len() / 8).unwrap_or(0);
        println!("Loaded end table from disk ({} entries).", n);
    }
    else
    {
        print!("Building end table (depth 21)... ");
        hash_end_populate(&solved_cube, 21);
        save_end_table();
        // Immediately mmap the file we just wrote so hash_end uses the fast path
        load_end_table();
        println!("Done. Saved to {}", END_TABLE_FILE);
    }
    let end = now.elapsed();
    print!("start up took {} seconds",end.as_secs());
    let mut cube = solved_cube;
    let mut testRandom = random_cube();

    /*panic::set_hook(Box::new(|_info| 
        {
        println!("Program panicked! {}",CALL_COUNT.load(Ordering::SeqCst));
        println!("huristics() was called {} times", CALL_COUNT.load(Ordering::SeqCst));
    }));*/
    print_cube(&testRandom);
    let unique_5_moves = get_unique_5_moves();
    // println!("Generated {} unique 5-move combinations.", unique_5_moves.len());
    let solve_time = Instant::now(); 
    loop
    {
        if testRandom == solved_cube || hash_end(&testRandom)
        {
            println!("solved");
            print!("x to stop solving else it will solve another random cube");
            let solve_end = solve_time.elapsed();
            print!("took {} seconds to solve",solve_end.as_secs());
            let mut s = String::new();
            io::stdin().read_line(&mut s).unwrap();
            let c = s.trim().chars().next().unwrap();

            if (c=='x')
            {
                break;
            }
            else
            {
                let mut testRandom = random_cube();
                print_cube(&testRandom);
            }
        }

        let mut best_val = 0;
        let mut best_cube = testRandom;
        let mut moved = false;

        for f in &unique_5_moves {
            let candidate = f(&testRandom);
            let score = swap_huristics(&candidate);
            
            if score > best_val && !FILTER.with(|filter| filter.borrow().contains(&candidate)) {
                best_val = score;
                best_cube = candidate;
            }
        }


        FILTER.with(|filter| filter.borrow_mut().insert(&best_cube));
        testRandom = best_cube;
    }
    let solve_end = solve_time.elapsed();
    print!("took {} seconds to solve",solve_end.as_secs());
    //this is recursive for better length way
    print!("{}",huristics(&mut testRandom));
    
    //print_cube(&testRandom);

    //move_front(&mut cube);
    //print_cube(&cube);
    /*println!("Solved cube:");
    print_cube(&cube);

    move_front(&mut cube);
    move_up(&mut cube);
    move_right(&mut cube);

    println!("After moves:");
    print_cube(&cube);
    */
}