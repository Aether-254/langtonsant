// Which entries of the results files depend on the start of the simulation?
// Every entry is run again with the joint and the squares moved by (c,c), so that the corner first makes c/2 more laps. The same end is expected.
// Usage: shift_check CORNERS THREADS RESULTS...     prints one line per entry
use std::{env,fs,sync::{Mutex,atomic::{AtomicUsize,Ordering::*}}};
const V:&str="RRRLRLLLLRRRRLRLLLLRLRRRRLLLLRLR";
const J:[&str;2]=["RRRLRLRRLLLLRRLLLLRRLRRRRLRLLLLRLRRRRLLLLRLR","RRRLRLLLLRRRRLRRLRRRRLRLLRLRRRRLRLLLLRRRRLRRRRLRLRLRRRRLRRRRLLLLRLLRRRRLLRLR"];
const LOC:i64=44; const N:i64=1500; const O:i64=450; const D:[(i64,i64);4]=[(0,1),(1,0),(0,-1),(-1,0)];
fn at(x:i64,y:i64)->usize{((y+O)*N+x+O) as usize}
fn turn(h:usize,l:u8)->usize{if l==b'L'{(h+3)%4}else{(h+1)%4}}
fn pieces(w:&[u8])->Option<Vec<Vec<u8>>>{ let v=V.as_bytes(); let is=|i:usize|w[i..].starts_with(v); let(mut i,mut last)=(0,0); let mut r=vec![];
 while i+96<=w.len(){ if is(i)&&is(i+32)&&is(i+64){ if i>last{r.push(w[last..i].to_vec())} while is(i){i+=32} last=i }else{i+=1} } if w.len()-last>=128{None}else{Some(r)} }
// end state in the last four laps, or the lap (counted from the shifted start) in which the ant is lost
fn run(g:&mut [u8],now:&mut [u8],c:&[String],ph:i64,kind:&str,sq:&[(i64,i64)],s:i64)->Result<Vec<Vec<Vec<u8>>>,i64>{
 g.fill(b'R');now.fill(0); let t=s/2; let laps=LOC+t; let x0=(8*laps+60)/4*4+if kind=="in"{2}else{0}; let y1=8*laps+120;
 let(mut dy,mut h)=(0,0); for z in c[0].bytes(){h=turn(h,z);dy+=D[h].1}
 for m in 0..9{ let q=(m+t)&1; let mut w=String::new(); let mut x=x0-6*m; if kind=="in"{let a=26+s+2*q;assert!((x-a)%4==0);w+=&V.repeat(((x-a)/4) as usize);w+=J[q as usize];x=a-6}
  assert!((x-2*m)%4==0); w+=&V.repeat(((x-2*m)/4) as usize); w+=&c[((m+t+ph)%c.len() as i64) as usize]; let mut y=2*m+dy;
  if kind=="out"{let b=dy+20+s-2*q;assert!((b-y)%4==0);w+=&V.repeat(((b-y)/4) as usize);w+=J[q as usize];y=b+6} w+=&V.repeat(((y1-6*m-y)/4+10) as usize);
  let(mut x,mut y,mut h)=(x0-6*m,2*m,0); for z in w.bytes(){let i=at(x,y); if now[i]==0{g[i]=z}else{assert!(now[i]==z,"laps contradict")} now[i]=if z==b'L'{b'R'}else{b'L'}; h=turn(h,z);x+=D[h].0;y+=D[h].1} }
 for q in sq{let i=at(q.0+s,q.1+s);g[i]=b'L'} let mut res=vec![];
 for m in 0..laps{ let(mut x,mut y,mut h)=(x0-6*m,2*m,0); let mut w=vec![];
  while y<y1-6*m{ if x< -O+3||y< -O+3||x>N-O-4||y>N-O-4||w.len()>60000{return Err(m-t)} let i=at(x,y); let z=if w.len()<96{V.as_bytes()[w.len()%32]}else{g[i]}; g[i]=if z==b'L'{b'R'}else{b'L'}; w.push(z); h=turn(h,z);x+=D[h].0;y+=D[h].1 }
  match pieces(&w){None=>return Err(m-t),Some(p)=>if m>=laps-4{res.push(p)}} }
 Ok(res)}
fn main(){ let a:Vec<String>=env::args().collect(); let cs:Vec<(String,Vec<String>)>=fs::read_to_string(&a[1]).unwrap().lines().filter(|l|!l.is_empty()).map(|l|{let mut q=l.split(' ').map(String::from);(q.next().unwrap(),q.collect())}).collect();
 let mut jobs=vec![]; for f in &a[3..]{ let mut cur=None; for l in fs::read_to_string(f).unwrap().lines(){ if let Some(s)=l.split(" squares ").nth(1){ let n:Vec<i64>=s.split(|c:char|!c.is_ascii_digit()&&c!='-').filter(|z|!z.is_empty()).map(|z|z.parse().unwrap()).collect(); let (n0,p,k):(String,i64,String)=cur.clone().unwrap(); jobs.push((n0,p,k,n.chunks(2).map(|z|(z[0],z[1])).collect::<Vec<_>>()))}
   else{let q:Vec<&str>=l.split(' ').collect(); if q.len()>3&&q[1].starts_with("ph"){cur=Some((q[0].to_string(),q[1][2..].parse().unwrap(),q[2].to_string()))}} } }
 let nx=AtomicUsize::new(0); let out=Mutex::new(vec![String::new();jobs.len()]);
 std::thread::scope(|sc|for _ in 0..a[2].parse::<usize>().unwrap(){sc.spawn(||{ let mut g=vec![0u8;(N*N) as usize]; let mut now=g.clone(); loop{ let j=nx.fetch_add(1,Relaxed); if j>=jobs.len(){break} let(n,p,k,s)=&jobs[j]; let c=&cs.iter().find(|z|z.0==*n).unwrap().1;
  let r0=run(&mut g,&mut now,c,*p,k,s,0); let head=format!("{} ph{} {} {:?}",n,p,k,s);
  let line=match r0{Err(m)=>format!("{} DIES lap {}",head,m),Ok(e)=>{ let settled=e[0]==e[2]&&e[1]==e[3]; let mut same=vec![];let mut other=vec![]; for i in 0..16{let sh=32+2*i; match run(&mut g,&mut now,c,*p,k,s,sh){Ok(z)if z==e=>same.push(sh),Ok(_)=>other.push(sh),_=>{}}}
   let kind=if same.len()==16{"ALWAYS"}else if same.is_empty()&&other.is_empty(){"START_ONLY"}else if same.is_empty(){"CHANGED"}else{"SOME"}; format!("{} {}{} end {:?} same {:?} other {:?}",head,kind,if settled{""}else{" UNSETTLED"},e[2..].iter().map(|p|p.iter().map(|z|z.len()).collect::<Vec<_>>()).collect::<Vec<_>>(),same,other)}};
  out.lock().unwrap()[j]=line; } });}); for l in out.lock().unwrap().iter(){println!("{}",l)} }
