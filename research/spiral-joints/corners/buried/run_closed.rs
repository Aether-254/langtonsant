// Runs finished pictures of closed_chain.py with nothing but the rule of the ant; knows no plan and changes no square.
// Usage: run_closed STEPS FILE...    Picture: "row column heading" of the ant, then rows (top first), X = black.
// The turns are cut at runs of three or more wall words V. Printed: how the pieces other than V and convex corners change over time.
use std::{env,fs}; const V:&[u8]=b"RRRLRLLLLRRRRLRLLLLRLRRRRLLLLRLR";
fn main(){ let a:Vec<String>=env::args().collect(); let steps:usize=a[1].parse().unwrap(); for f in &a[2..]{
 let t=fs::read_to_string(f).unwrap(); let mut l=t.lines(); let h0:Vec<i64>=l.next().unwrap().split_whitespace().map(|z|z.parse().unwrap()).collect(); let rows:Vec<&str>=l.collect();
 let pad=4000i64; let wd=rows.iter().map(|r|r.len()).max().unwrap() as i64+2*pad; let ht=rows.len() as i64+2*pad; let mut g=vec![0u8;(wd*ht) as usize]; let mut black=0;
 for (r,s) in rows.iter().enumerate(){for (c,ch) in s.bytes().enumerate(){ if ch==b'X'{g[((r as i64+pad)*wd+c as i64+pad) as usize]=1;black+=1} }}
 let(mut r,mut c,mut d)=(h0[0]+pad,h0[1]+pad,h0[2] as usize); let mv=[(-1i64,0i64),(0,1),(1,0),(0,-1)]; let mut w=Vec::with_capacity(steps); let mut edge=false;
 for _ in 0..steps{ if r<1||c<1||r>=ht-1||c>=wd-1{edge=true;break} let i=(r*wd+c) as usize; let b=g[i]; g[i]=1-b; w.push(if b==1{b'L'}else{b'R'}); d=(d+if b==1{3}else{1})%4; r+=mv[d].0;c+=mv[d].1 }
 let n=w.len(); let hw=n>4000&&w[n-3104..n-104]==w[n-3000..];
 let is=|i:usize|i+32<=n&&&w[i..i+32]==V; let mut ps:Vec<usize>=vec![]; let(mut i,mut last)=(0,None); while i+96<=n{ if is(i)&&is(i+32)&&is(i+64){ if let Some(z)=last{ps.push(i-z)} while is(i){i+=32} last=Some(i)}else{i+=1} }
 // a lap = pieces between two groups of five convex corners; convex corners have 213+30k turns, k=3..7
 let conv=|z:usize|z>=303&&z<=423&&(z-213)%30==0; let mut laps:Vec<Vec<usize>>=vec![vec![]]; let mut k=0; for z in ps{ if conv(z){k+=1; if k==5{laps.push(vec![]);k=0}}else{laps.last_mut().unwrap().push(z)} }
 laps.pop(); println!("{}: {} black, {} steps, {}{}, {} full laps",f,black,n,if hw{"HIGHWAY"}else{"no highway"},if edge{", left the array"}else{""},laps.len());
 let mut s=String::new(); let mut old=(vec![],0,0); for (m,l) in laps.iter().enumerate(){ let j=l.iter().filter(|z|**z==44||**z==76).count(); let mut o:Vec<usize>=l.iter().filter(|z|**z!=44&&**z!=76).cloned().collect(); if o.len()==1&&[113,193].contains(&o[0]){o=vec![113,193]} else if o.len()==1&&[149,265].contains(&o[0]){o=vec![149,265]} else{o=vec![0]}
  if m==0||o!=old.0||j!=old.1{ if m>0{s+=&format!("  laps {}..{}: {} + {} joints\n",old.2,m-1,if old.0==[0]{"changing".into()}else{format!("corner {}/{}",old.0[0],old.0[1])},old.1)} old=(o,j,m)} }
 if !laps.is_empty(){s+=&format!("  laps {}..{}: {} + {} joints\n",old.2,laps.len()-1,if old.0==[0]{"changing".into()}else{format!("corner {}/{}",old.0[0],old.0[1])},old.1)} print!("{}",s);
}}
