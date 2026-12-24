// independent plain simulation: board file, json-free lap word list on argv file
use std::{env,fs};
fn main(){let a:Vec<String>=env::args().collect();let s=fs::read_to_string(&a[1]).unwrap();let laps:usize=a[2].parse().unwrap();let mut l=s.lines();let p:Vec<i64>=l.next().unwrap().split(' ').map(|x|x.parse().unwrap()).collect();
 let n=3000i64;let mut g=vec![0u8;(n*n) as usize];let(mut r,mut c,mut d)=(p[0]+1400,p[1]+1400,p[2]);let mut black=0;for(i,t) in l.enumerate(){for(j,b) in t.bytes().enumerate(){if b==b'X'{g[((i as i64+1400)*n+j as i64+1400) as usize]=1;black+=1}}}
 let w=fs::read_to_string(&a[3]).unwrap();let w:Vec<&str>=w.lines().collect();let v="RRRLRLLLLRRRRLRLLLLRLRRRRLLLLRLR";
 let mut step=|e:u8|->bool{let q=&mut g[(r*n+c) as usize];let b=*q;*q^=1;if (b==1)!=(e==b'L'){return false} d=if b==1{(d+3)%4}else{(d+1)%4};match d{0=>r-=1,1=>c+=1,2=>r+=1,_=>c-=1};true};
 let mut t=0u64;let mut conc=0;for m in 0..laps{for x in &w{let f:Vec<&str>=x.split(' ').collect();let k=f[0].parse::<usize>().unwrap()+m*f[1].parse::<usize>().unwrap();for e in v.repeat(k).bytes().chain(f[2].bytes()){if !step(e){println!("MISMATCH lap {} step {}",m,t);return} t+=1}if f[2].len()<120{conc+=1}}}
 println!("{}: {} black, {} laps matched exactly, {} steps, concave corner seen {} times",a[1],black,laps,t,conc)}
