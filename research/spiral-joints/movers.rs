use std::{collections::{HashMap,BTreeMap},sync::{Mutex,atomic::{AtomicUsize,Ordering::*}},env,fs};
const S:usize=2048; const O:usize=S/2*S+S/2;
const D:[isize;4]=[S as isize,1,-(S as isize),-1];
const VS:&str="RRRLRLLLLRRRRLRLLLLRLRRRRLLLLRLR";
#[derive(Clone)] struct St{g:Vec<u8>,p:usize,h:usize}
impl St{ #[inline] fn go(&mut self,n:usize,out:&mut Vec<u8>){ for _ in 0..n{ let c=self.g[self.p]; out.push(c); self.g[self.p]=c^1; self.h=if c==1{(self.h+3)&3}else{(self.h+1)&3}; self.p=(self.p as isize+D[self.h]) as usize; } } }
type Tok=(usize,Vec<u8>,usize); // number of V, the fixed word after it, start
fn tokens(w:&[u8],v:&[u8])->Vec<Tok>{ let v3=[v,v,v].concat(); let mut r=vec![]; let mut i=0;
  while i+96<=w.len(){ if w[i]==v3[0]&&w[i..i+96]==v3[..]{ let mut j=i; while j+32<=w.len()&&&w[j..j+32]==v{j+=32} r.push((i,j)); i=j }else{i+=1} }
  (0..r.len().saturating_sub(1)).map(|k|((r[k].1-r[k].0)/32,w[r[k].1..r[k+1].0].to_vec(),r[k].0)).collect() }

// each stable joint: (V increment, word, drift along the wall; None for a corner)
type J=(isize,Vec<u8>,Option<isize>);
#[derive(Clone,PartialEq,Eq,Hash,PartialOrd,Ord,Debug)] enum Res{Highway,Edge,Reg(Vec<J>),Other}
fn xy(p:u32)->(isize,isize){((p as usize%S) as isize,(p as usize/S) as isize)}
fn canon(mut x:Vec<J>)->Vec<J>{let mut b=x.clone(); for _ in 0..x.len(){x.rotate_left(1); if x<b{b=x.clone()}} b}
fn classify(w:&[u8],q:&[u32],v:&[u8])->Res{ let mut t=tokens(w,v); t.pop(); let n=t.len();
  for p in 1..=100{ if n<3*p+1{break}
    if (n-3*p..n-2*p).all(|i|t[i].1==t[i+p].1&&t[i+p].1==t[i+2*p].1&&t[i+2*p].0+t[i].0==2*t[i+p].0){
      let dir=|i:usize|{let a=xy(q[t[i].2]);let b=xy(q[t[i].2+32]);((b.0-a.0)/4,(b.1-a.1)/4)};
      let r:Vec<J>=(n-1-p..n-1).map(|i|{ let e=|i:usize|xy(q[t[i].2+32*t[i].0]); let d=dir(i); let(a,b)=(e(i),e(i-p));
        let dr=if dir(i+1)==d{Some((a.0-b.0)*d.0+(a.1-b.1)*d.1)}else{None}; (t[i].0 as isize-t[i-p].0 as isize,t[i].1.clone(),dr)}).collect();
      if r.iter().any(|x|x.0!=0){return Res::Reg(canon(r))} } } Res::Other }
struct W{g:St,w:Vec<u8>,q:Vec<u32>}
impl W{fn trial(&mut self,b:&St,f:&[usize],v:&[u8],max:usize)->Res{ self.g.g.copy_from_slice(&b.g);self.g.p=b.p;self.g.h=b.h;for &c in f{self.g.g[c]^=1} self.w.clear();self.q.clear();
  while self.w.len()<max{ for _ in 0..10000{self.q.push(self.g.p as u32);self.g.go(1,&mut self.w)} let n=self.w.len(); let w=&self.w; if n>=5200&&w[n-5200..n-104]==w[n-5096..]{return Res::Highway}
   let(x,y)=(self.g.p%S,self.g.p/S); if x<240||x>S-240||y<240||y>S-240{return if n>=1500&&w[n-1500..n-104]==w[n-1396..]{Res::Highway}else{Res::Edge}} } classify(&self.w,&self.q,v)}}
fn batch(name:&str,b:&St,js:&[Vec<usize>],v:&[u8],max:usize,base:&Res)->BTreeMap<Res,(usize,Vec<usize>)>{
  let nx=AtomicUsize::new(0); let m=Mutex::new(BTreeMap::<Res,(usize,Vec<usize>)>::new());
  std::thread::scope(|sc|for _ in 0..6{sc.spawn(||{let mut w=W{g:b.clone(),w:vec![],q:vec![]}; loop{let i=nx.fetch_add(1,Relaxed); if i>=js.len(){break} let mut r=w.trial(b,&js[i],v,max); if r==Res::Other{r=w.trial(b,&js[i],v,4000000)} m.lock().unwrap().entry(r).or_insert((0,js[i].clone())).0+=1; }});});
  let m=m.into_inner().unwrap(); let c=|f:&dyn Fn(&Res)->bool|m.iter().filter(|x|f(x.0)).map(|x|x.1.0).sum::<usize>();
  let bw:Vec<Vec<u8>>=if let Res::Reg(r)=base{r.iter().filter(|x|x.2.is_some()).map(|x|x.1.clone()).collect()}else{vec![]};
  let mut lens=BTreeMap::<(usize,isize),usize>::new(); let mut mv=vec![];
  for(r,(n,ex)) in &m{ if let Res::Reg(j)=r{ for x in j{ if let Some(d)=x.2{ if !bw.contains(&x.1){*lens.entry((x.1.len(),d)).or_default()+=n} } } if j.iter().any(|x|x.0<0||x.2.map_or(false,|d|d!=0)){mv.push((n,ex,j))} } }
  println!("[{}] trials={} highway={} same={} new={} ({} kinds) other={} edge={} MOVING={}",name,js.len(),c(&|r|*r==Res::Highway),c(&|r|r==base),c(&|r|matches!(r,Res::Reg(_))&&r!=base),m.keys().filter(|r|matches!(r,Res::Reg(_))&&*r!=base).count(),c(&|r|*r==Res::Other),c(&|r|*r==Res::Edge),mv.iter().map(|x|*x.0).sum::<usize>());
  println!("   new scars (len,drift):count {:?}",lens);
  for x in mv.iter().take(8){println!("   MOVER n={} flips={:?} {:?}",x.0,x.1,x.2.iter().map(|y|(y.0,y.1.len(),y.2)).collect::<Vec<_>>())}
  if let Some(x)=m.get(&Res::Other){println!("   OTHER ex {:?}",x.1)} m }
fn combos(c:&[usize],k:usize)->Vec<Vec<usize>>{let mut r=vec![];for i in 0..c.len(){r.push(vec![c[i]]);if k>1{for j in i+1..c.len(){r.push(vec![c[i],c[j]]);if k>2{for l in j+1..c.len(){r.push(vec![c[i],c[j],c[l]])}}}}}r}
fn thin(mut x:Vec<Vec<usize>>,cap:usize)->Vec<Vec<usize>>{let mut s=88172645463325252u64;let n=x.len();for i in 0..cap.min(n){s^=s<<13;s^=s>>7;s^=s<<17;x.swap(i,i+(s as usize)%(n-i))}x.truncate(cap);x}
fn main(){ let id=env::args().nth(1).unwrap(); let max=1200000; let cap:usize=env::args().nth(2).unwrap().parse().unwrap();
  let v:Vec<u8>=VS.bytes().map(|c|(c==b'L') as u8).collect();
  let f=fs::read_to_string("seeds.txt").unwrap(); let l:Vec<&str>=f.lines().find(|l|l.split(' ').next()==Some(id.as_str())).unwrap().split(' ').collect();
  let at=|x:isize,y:isize|(O as isize+y*S as isize+x) as usize;
  let mut b=St{g:vec![0;S*S],p:at(l[1].parse().unwrap(),l[2].parse().unwrap()),h:l[3].parse().unwrap()};
  for c in &l[4..]{let(x,y)=c.split_once(',').unwrap(); b.g[at(x.parse().unwrap(),y.parse().unwrap())]=1}

  let mut w=vec![]; b.go(1200000,&mut w);
  let mut z=W{g:b.clone(),w:vec![],q:vec![]}; let base=z.trial(&b,&[],&v,max); let Res::Reg(ref bj)=base else{panic!()};
  println!("== {} base {:?}",id,bj.iter().map(|x|(x.0,x.1.len(),x.2)).collect::<Vec<_>>());
  let (tw,tq)=(z.w[..200000].to_vec(),z.q[..200000].to_vec()); let tk=tokens(&tw,&v); let p=bj.len();
  let uniq=|a:usize,b:usize,q:&Vec<u32>|{let mut c:Vec<usize>=q[a..b].iter().map(|&x|x as usize).collect();c.sort();c.dedup();c};
  // writers: every 3-square flip at the middle of a clean wall
  
  for r in 0..p{ if tk[r].0<40{continue} let c0=tk[r].2+32*(tk[r].0/2); let dv=tq[c0+32] as isize-tq[c0] as isize; let c=uniq(c0-32,c0+64,&tq);
    let js:Vec<_>=combos(&c,3).into_iter().filter(|x|x.len()==3).collect(); let m=batch(&format!("write wall {}",r),&b,&js,&v,700000,&base);
    let ws:Vec<Vec<usize>>=m.iter().filter(|(k,_)|matches!(k,Res::Reg(j) if j.len()>p)).map(|(_,x)|x.1.clone()).collect(); if ws.is_empty(){continue}
    let sh=|q:&Vec<usize>,z:isize|->Vec<usize>{q.iter().map(|&c|(c as isize+dv*z) as usize).collect()};
    let half=(tk[r].0/2) as isize;
    // A: one joint at every position of the wall, both corners included
    let js:Vec<_>=ws.iter().flat_map(|q|(-half-8..=half+8).map(move|z|sh(q,z))).collect(); batch("A one scar, every position",&b,&js,&v,max,&base);
    // B: two joints written at once, offsets -12..12
    let mut js=vec![]; for x in &ws{for y in &ws{for z in -12..=12{ let mut f=x.clone();for c in sh(y,z){if let Some(i)=f.iter().position(|&a|a==c){f.remove(i);}else{f.push(c)}} if !f.is_empty(){js.push(f)} }}} batch("B two scars at once",&b,&js,&v,max,&base);
    // C: more flips next to a joint that has settled
    for (n,q) in ws.iter().enumerate(){ let mut s=b.clone(); for &c in q{s.g[c]^=1} let mut u=vec![]; s.go(400000,&mut u);
      let sb=z.trial(&s,&[],&v,max); let Res::Reg(ref sj)=sb else{println!("scar {} unstable",n);continue}; let tk=tokens(&z.w[..250000],&v);
      let mut c=vec![]; for t in tk.iter().take(sj.len()+1){ if !bj.iter().any(|x|x.1==t.1){let e=t.2+32*t.0; c=uniq(e.saturating_sub(64),e+t.1.len()+64,&z.q); break} }
      if c.is_empty(){println!("scar {} no new word",n);continue}
      if n<2{batch(&format!("C scar {} neighbourhood, {} cells",n,c.len()),&s,&thin(combos(&c,3),cap),&v,max,&sb);} }
    // D: a joint next to a corner, then flips around it
    for q in ws.iter().take(1){ for z0 in [-half-1,-half+2,half-2,half+1]{ let mut s=b.clone(); for c in sh(q,z0){s.g[c]^=1} if !matches!(z.trial(&s,&[],&v,max),Res::Reg(_)){println!("D z={} no spiral",z0);continue} let mut u=vec![]; s.go(50000,&mut u);
      let sb=z.trial(&s,&[],&v,max); let Res::Reg(ref sj)=sb else{continue}; if sb==base{continue} let tk=tokens(&z.w[..250000],&v); let mut c=vec![];
      for t in tk.iter().take(sj.len()+1){ if !bj.iter().any(|x|x.1==t.1){let e=t.2+32*t.0; c=uniq(e.saturating_sub(96),e+t.1.len()+96,&z.q); break} }
      if c.is_empty(){continue} batch(&format!("D scar near corner z={} ({} cells)",z0,c.len()),&s,&thin(combos(&c,3),cap/2),&v,max,&sb); } } }
}
