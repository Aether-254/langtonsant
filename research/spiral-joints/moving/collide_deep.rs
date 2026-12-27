// collide2.rs with 128-bit columns: the ant is followed down to 70 rows below the top of the wall instead of 14. Speeds and periods of the pieces are given, not measured.
// Collisions of two settled pieces on an infinite wall of V, also with a few squares changed between them: what is left afterwards?
// A V that is cut off at either end of the turning word is not counted as a piece.
// usage: collide2 walls.spec PIECES SECONDS THREADS SEED FLIPS     PIECES: lines "NAME dx dy BELOW masks" as printed by forward2.rs
// The first 32 rounds take every pair at 16 distances and 2 phases with nothing changed; later rounds are random with 1 to FLIPS changed squares.
// Then 90 laps, and forward2.rs' cutting of the turning word into pieces.
use std::{collections::HashMap,env,fs};
const DX:[i32;4]=[0,1,0,-1]; const DY:[i32;4]=[1,0,-1,0]; const O:i32=1024; const TOP:i32=90; const LOW:i32=20; const DM:u128=!0<<LOW;
struct Wall{px:i32,a:i32,b:u32,x0:i32,y0:i32,h0:usize,mir:bool,p:Vec<u128>,t:Vec<u128>,tb:i32}
#[derive(Clone,Copy)] struct Side{ox:i32,oy:i32}
fn sh(v:u128,d:i32)->u128{if d>=0{v<<d}else{v>>-d}}
impl Wall{ fn clean(&self,s:Side,l:i32,x:i32)->u128{sh(self.p[(x-s.ox-self.a*l).rem_euclid(self.px)as usize],s.oy)}
  fn is_start(&self,s:Side,l:i32,x:i32)->bool{(x-self.x0-s.ox-self.a*l).rem_euclid(self.px)==0} }
#[derive(Clone)] struct Bd{lo:i32,hi:i32,c:Vec<u128>} // columns lo..=hi; clean L for x<lo, clean R for x>hi
enum E{Ok,Height,Back,Left,Long}
struct Sim<'a>{w:&'a Wall,v:&'a Wall,g:Vec<u128>,min_read:i32,steps:u128,word:Vec<u8>,rec:bool,xs:i32,xe:i32}
impl<'a> Sim<'a>{
  fn lap(&mut self,l:Side,r:Side,n:i32,b:&mut Bd)->E{ let w=self.w; let v=self.v; let mut x=b.hi.max(b.lo-1)+1; while !w.is_start(r,n,x){x+=1} let xs=x; let lo=b.lo.min(b.hi+1);
    for k in 0..=w.tb{self.g[(x+k+O)as usize]=sh(w.t[(w.tb+k)as usize],r.oy)}
    for c in lo-8..x{self.g[(c+O)as usize]=if c<b.lo{v.clean(l,n,c)}else if c>b.hi{w.clean(r,n,c)}else{b.c[(c-b.lo)as usize]}}
    let mut filled=lo-8; let(mut y,mut h)=(w.y0+r.oy,w.h0); let mut mn=x+1; let mut st=0; self.word.clear();
    loop{ if x<mn{mn=x; if x<filled+2{for c in filled-8..filled{self.g[(c+O)as usize]=v.clean(l,n,c)} filled-=8;}
        if x<b.lo&&h==v.h0&&y==v.y0+l.oy&&v.is_start(l,n,x)&&(1..=2).all(|k|(self.g[(x+k+O)as usize]^sh(v.t[(v.tb+k)as usize],l.oy))&DM==0){break}
        if x<lo-160{return E::Left} }
      if y<2||y>124{return E::Height} if x>xs+w.tb-2{return E::Back} st+=1; if st>60000{return E::Long}
      self.min_read=self.min_read.min(y); let i=(x+O)as usize; let q=self.g[i]>>y&1==1; self.g[i]^=1<<y; if self.rec{self.word.push(q as u8)}
      h=if q!=w.mir{(h+3)&3}else{(h+1)&3}; x+=DX[h]; y+=DY[h]; }
    self.steps+=st as u128; self.xs=xs; self.xe=x; let(u,e)=(x+3,xs+2); let get=|c:i32|self.g[(c+O)as usize]>>w.b;
    let mut nlo=e+1; for c in u..=e{if (get(c)^v.clean(l,n+1,c))&DM!=0{nlo=c;break}}
    if nlo==e+1{while (w.clean(r,n+1,nlo)^v.clean(l,n+1,nlo))&DM==0&&nlo<e+1+w.px{nlo+=1}}
    let mut nhi=u-1; for c in (u..=e).rev(){if (get(c)^w.clean(r,n+1,c))&DM!=0{nhi=c;break}}
    if nhi==u-1{while (w.clean(r,n+1,nhi)^v.clean(l,n+1,nhi))&DM==0&&nhi>u-1-w.px{nhi-=1}}
    b.c.clear(); for c in nlo..=nhi{b.c.push(get(c))} b.lo=nlo;b.hi=nhi; E::Ok } }
fn key(w:&Wall,r:Side,b:&Bd,n:i32)->Vec<u128>{let mut k=vec![(b.lo-r.ox-w.a*n).rem_euclid(w.px)as u128,(b.hi-b.lo+1000)as u128];k.extend(b.c.iter().map(|m|m&DM));k}
// What an unresolved picture consists of: 72 more laps, each turning word cut at runs of two or more clean words. If the same pieces come back
// after M laps, gives M and for every piece its length in each phase and how many columns it moves in M laps.
fn speeds(s:&mut Sim,l:Side,r:Side,b:&Bd,n0:i32)->String{ let w=s.w; let q:Vec<u8>=CLEAN.iter().map(|&c|(c==b'L')as u8).collect();
  let mut b=b.clone(); let mr=s.min_read; s.rec=true; let mut laps:Vec<Vec<(u128,usize,i32)>>=vec![]; for n in n0..n0+72{ if let E::Ok=s.lap(l,r,n,&mut b){}else{s.rec=false;s.min_read=mr;return format!("LOST after {} laps",(n-n0)/24*24)}
    let z=&s.word; let(mut x,mut h)=(s.xs,w.h0); let is=|i:usize|i+32<=z.len()&&z[i..i+32]==q[..]; let mut v=vec![]; let(mut i,mut last)=(0,0); let mut xx=vec![x]; for &c in z.iter(){h=if (c==1)!=w.mir{(h+3)&3}else{(h+1)&3}; x+=DX[h]; xx.push(x)}
    let mut push=|a:usize,e:usize|{ if e>a{ v.push((z[a..e].iter().fold(0xcbf29ce484222325u128,|h,&c|(h^(c as u128+1)).wrapping_mul(0x100000001b3)),e-a,xx[a])) } };
    while i<z.len(){ if is(i)&&(is(i+32)||i+32==z.len()){ if !(last==0&&i<32&&z[..i]==q[32-i..]){push(last,i)} while is(i){i+=32} last=i }else{i+=1} } if z.len()-last>=32||z[last..]!=q[..z.len()-last]{push(last,z.len())} laps.push(v) }
  s.rec=false; s.min_read=mr; let n=laps.len(); for m in 1..=24{ if (n-m-24..n-m).all(|i|laps[i].len()==laps[i+m].len()&&laps[i].iter().zip(&laps[i+m]).all(|(a,b)|a.0==b.0)){
     let i=(n-m-24)/24*24; let mut o:Vec<String>=vec![]; for j in 0..laps[i].len(){ let ok=(i..i+m).all(|k|laps[k].len()>j); let mut len:Vec<usize>=if ok{(i..i+m).map(|k|laps[k][j].1).collect()}else{vec![]}; let r=(0..len.len()).min_by_key(|&r|{let mut c=len.clone();c.rotate_left(r);c}).unwrap_or(0); len.rotate_left(r); o.push(format!("{:?} moves {}",len,laps[i+m][j].2-laps[i][j].2)) } return format!("period {}: {}",m,o.join(" | ")) } }
  format!("NOT PERIODIC, pieces per lap {:?}",laps.iter().step_by(12).map(|l|l.len()).collect::<Vec<_>>()) }
const CLEAN:&[u8;32]=b"RRRLRLLLLRRRRLRLLLLRLRRRRLLLLRLR";
#[derive(Default)] struct Tally{heal:u128,stat:u128,mover:u128,unres:u128,deep:u128,esc:[u128;4],cyc:HashMap<Vec<u128>,(u128,i32,i32,Bd)>,wide:Vec<(i32,i32,Bd)>,sorts:HashMap<String,(u128,Bd)>}
impl Default for Bd{fn default()->Self{Bd{lo:0,hi:0,c:vec![]}}}
fn trial(s:&mut Sim,l:Side,r:Side,b0:&Bd,laps:i32,t:&mut Tally){ let(w,v)=(s.w,s.v); let same=(0..w.px).all(|x|v.clean(l,0,x)==w.clean(r,0,x)); let mut b=b0.clone(); let mut hist:Vec<(Vec<u128>,i32)>=vec![(key(w,r,&b,0),b.lo)]; s.min_read=99;
  for n in 0..laps{ match s.lap(l,r,n,&mut b){E::Ok=>{},E::Height=>{t.esc[0]+=1;return},E::Back=>{t.esc[1]+=1;return},E::Left=>{t.esc[2]+=1;return},E::Long=>{t.esc[3]+=1;return}}
    if s.min_read<LOW+w.b as i32{t.deep+=1;return}
    if same&&b.lo>b.hi{t.heal+=1;return}
    let k=key(w,r,&b,n+1); if let Some(i)=hist.iter().rposition(|h|h.0==k){ let m=(hist.len()-i)as i32; let d=b.lo-hist[i].1; if d==0{t.stat+=1}else{t.mover+=1}
      let c=hist[i..].iter().map(|h|&h.0).min().unwrap().clone(); let e=t.cyc.entry(c).or_insert((0,m,d,b0.clone())); e.0+=1; return }
    hist.push((k,b.lo)); }
  t.unres+=1; { let k=speeds(s,l,r,&b,laps); let e=t.sorts.entry(k).or_insert((0,b0.clone())); e.0+=1; } if t.wide.len()<5{t.wide.push((b.lo,b.hi,b0.clone()))} }
struct Pc{name:String,l:Side,r:Side,b:Bd,n:i32,m:i32,d:i32} // settled piece before lap n (even)
fn shb(b:&Bd,dx:i32,dy:i32)->Bd{Bd{lo:b.lo+dx,hi:b.hi+dx,c:b.c.iter().map(|&c|sh(c,dy)).collect()}}
struct Rng(u64); impl Rng{fn b(&mut self,k:u128)->u128{let k=k as u64;self.0^=self.0<<13;self.0^=self.0>>7;self.0^=self.0<<17;(self.0.wrapping_mul(0x2545F4914F6CDD1D)>>20)as u128%k as u128}}
fn main(){ let a:Vec<String>=env::args().collect(); let f=fs::read_to_string(&a[1]).unwrap(); let secs:u128=a[3].parse().unwrap(); let th:u128=a[4].parse().unwrap(); let seed:u128=a[5].parse().unwrap(); let most:u128=a[6].parse().unwrap();
 let mk=||{let q:Vec<&str>=f.lines().next().unwrap().split(' ').collect(); let v:Vec<u128>=q[1..].iter().map(|x|x.parse().unwrap()).collect(); let px=v[2]as usize; let tb=v[9]as i32; Wall{mir:v[1]==1,px:v[2]as i32,a:v[3]as i32,b:v[4]as u32,x0:v[6]as i32,y0:v[7]as i32+50,h0:v[8]as usize,tb,p:v[10..10+px].iter().map(|z|z<<50).collect(),t:v[10+px..].iter().map(|z|z<<50).collect()}};
 let w=mk(); let new=||Sim{w:&w,v:&w,g:vec![0;2048],min_read:99,steps:0,word:vec![],rec:false,xs:0,xe:0};
 // pieces: lines "NAME dx dy masks" with bit 0 = row TOP-be-1 for the given be; settled for 24 laps
 let mut ps:Vec<Pc>=vec![]; { let mut s=new(); for z in fs::read_to_string(&a[2]).unwrap().lines(){ let q:Vec<&str>=z.split(' ').collect(); let(dx,dy,be)=(q[1].parse::<i32>().unwrap(),q[2].parse::<i32>().unwrap(),q[3].parse::<i32>().unwrap()); let cs:Vec<u128>=q[4].split(',').map(|x|x.parse::<u128>().unwrap()<<(TOP-be-1)).collect(); let mut done=false;
   for v in 0..8{ let(o,fill)=(v%4,v>3); let r=Side{ox:o,oy:0}; let l=Side{ox:o+dx,oy:dy}; let mut b=Bd{lo:0,hi:cs.len()as i32-1,c:cs.clone()};
     if fill&&dy<0{for x in 0..=b.hi{b.c[x as usize]|=w.clean(l,0,x)&((1<<(TOP-be))-1)}} // as in forward.rs: for small windows the left wall goes on below the window
     s.min_read=99; let mut h=vec![]; let ok=(0..32).all(|n|{let e=matches!(s.lap(l,r,n,&mut b),E::Ok); h.push((key(&w,r,&b,n+1),b.clone())); e}); if !ok||s.min_read<LOW+w.b as i32{continue}
     let(m,d)=if q[0]=="p38"{(1,2)}else if dy<0{(2,-4)}else if dy==0{(2,0)}else{(2,4)}; ps.push(Pc{name:q[0].into(),l,r,b:b.clone(),n:32,m,d}); done=true; break } if !done{println!("SKIP {}",q[0])} } }
 for p in &ps{println!("PIECE {} dx {} dy {} period {} drift {} width {}",p.name,p.l.ox-p.r.ox,p.l.oy,p.m,p.d,p.b.hi-p.b.lo+1)}
 let sp=|p:&Pc|p.d as f64/p.m as f64; let mut pairs=vec![]; for i in 0..ps.len(){for j in 0..ps.len(){ if sp(&ps[i])>sp(&ps[j]){pairs.push((i,j))} }} println!("PAIRS {}",pairs.len()); // left piece i moves right, seen from right piece j
 let t0=std::time::Instant::now(); let tal=std::sync::Mutex::new(std::collections::BTreeMap::<String,(u128,String)>::new());
 std::thread::scope(|sc|for t in 0..th{ let(ps,pairs,tal,new,w)=(&ps,&pairs,&tal,&new,&w); sc.spawn(move||{ let mut s=new(); let mut g=Rng(((seed*1000+t+1)as u64).wrapping_mul(0x9E3779B97F4A7C15)|1); let mut loc=std::collections::BTreeMap::<String,(u128,String)>::new(); let mut it=t;
  while (t0.elapsed().as_secs()as u128)<secs{ let(i,j)=pairs[(it as usize)%pairs.len()]; let round=it/pairs.len()as u128; it+=th; let(p,q)=(&ps[i],&ps[j]);
   // q as it is, p to its left: the clean side between them is q.l; one of the two may be a lap behind
   let gap=4*(if round<32{round%16}else{g.b(16)})as i32; let late=if round<32{(round/16)as i32}else{g.b(2)as i32}; let mut pb=p.b.clone(); let mut pr=p.r; let mut pl=p.l; if late==1{ if let E::Ok=s.lap(p.l,p.r,p.n,&mut pb){}else{continue} // the picture of lap n+1 used at lap n: sides move by w.a
     pr.ox+=w.a;pl.ox+=w.a; }
   let mut x=q.b.lo-1-pb.hi-4-gap; while (pr.ox+x-q.l.ox).rem_euclid(4)!=0{x-=1} let y=q.l.oy-pr.oy; let pb=shb(&pb,x,y); let l=Side{ox:pl.ox+x,oy:pl.oy+y}; if l.oy< -16||l.oy>16{continue}
   let mut b=Bd{lo:pb.lo,hi:q.b.hi,c:vec![]}; for c in b.lo..=b.hi{ b.c.push(if c<=pb.hi{pb.c[(c-pb.lo)as usize]}else if c<q.b.lo{w.clean(q.l,q.n,c)}else{q.b.c[(c-q.b.lo)as usize]}) }
   let nf=if round<32{0}else{1+g.b(most)}; let mut fl=vec![]; for _ in 0..nf{ let c=pb.hi-6+g.b((q.b.lo-pb.hi+12)as u128)as i32; let r=TOP+q.l.oy-5+g.b(9)as i32; if c<b.lo||c>b.hi||r<LOW||r>118{continue} b.c[(c-b.lo)as usize]^=1<<r; fl.push((c,r-TOP)); }
   let b0=if nf>0{b.clone()}else{Bd::default()}; s.min_read=99; let mut dead=None; for n in q.n..q.n+90{ match s.lap(l,q.r,n,&mut b){E::Ok=>{},_=>{dead=Some(n-q.n);break}} if s.min_read<LOW+w.b as i32{dead=Some(-1);break} }
   let k=match dead{Some(-1)=>"too deep".to_string(),Some(_)=>"wall lost".to_string(),None=>{let z=speeds(&mut s,l,q.r,&b,q.n+90); if z.starts_with("LOST"){"wall lost late".into()}else{z}}};
   let kind=if k.starts_with("period"){ let mv:Vec<i32>=k.split("moves ").skip(1).map(|x|x.split(' ').next().unwrap().parse().unwrap()).collect(); let m:i32=k[7..].split(':').next().unwrap().parse().unwrap(); let mut v:Vec<String>=mv.iter().map(|d|format!("{}",*d as f64/m as f64)).collect(); if v.is_empty(){v.push("clean wall".into())} let odd=mv.iter().any(|d|(*d).abs()!=2*m&&*d!=0)||m>2; format!("{}{} pieces, speeds {}",if odd{"!! "}else{""},mv.len(),v.join(" ")) }else if k.starts_with("NOT"){"!! not periodic".into()}else{k.clone()};
   if round<32&&k.starts_with("period"){let e=loc.entry(format!("PAIR {} + {} nothing changed: {}",p.name,q.name,k)).or_insert((0,String::new()));e.0+=1}
   let e=loc.entry(kind.clone()).or_insert((0,String::new())); e.0+=1; if e.1.is_empty()&&(k.starts_with("period")||kind.starts_with("!!")){e.1=format!("{} then {} gap {} late {} flips {:?} -> {} BOARD70 left {} {} right {} from {} columns {:?}",p.name,q.name,gap,late,fl,k,l.ox.rem_euclid(4),l.oy,q.r.ox.rem_euclid(4),b0.lo,b0.c.iter().map(|c|c>>(TOP-70)).collect::<Vec<_>>())} }
  let mut o=tal.lock().unwrap(); for(k,v) in loc{let e=o.entry(k).or_insert((0,v.1.clone())); e.0+=v.0;} }); });
 for(k,v) in tal.lock().unwrap().iter(){println!("{} x {} :: {}",v.0,k,v.1)} }
