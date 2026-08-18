################################################################################
# 
# the functions in this file illustrate the algorithms determining d_lambda
# and w_lambda which are described in the paper
# "On subsequences and certain elements which determine various cells in $S_n$"
# by T.P. McDonough (tpd@aber.ac.uk) and C.A. Pallikaros (pallikar@ucy.ac.cy)
#
# some basic functions are contained in the associated file "basic_routines.gap"
#
# computations using these functions are contained the file "word_programs.gap"
#
# various information variables
#
info_check_d_regions:=NewInfoClass("info_check_d_regions");
info_d_lambda:=NewInfoClass("info_d_lambda");
info_check_w_regions:=NewInfoClass("info_check_w_regions");
info_w_lambda:=NewInfoClass("info_w_lambda");
info_w_lambda_prefixes:=NewInfoClass("info_w_lambda_prefixes");
info_d_lambda_prefixes:=NewInfoClass("info_d_lambda_prefixes");
#
# set level to 0 for no diagnostic output (default)
# set level to 1, 2, 3, 4 or 5 for increasing levels of diagnostic output
#
SetInfoLevel(info_check_d_regions,0);
SetInfoLevel(info_d_lambda,0);
SetInfoLevel(info_check_w_regions,0);
SetInfoLevel(info_w_lambda,0);
SetInfoLevel(info_w_lambda_prefixes,0);
SetInfoLevel(info_d_lambda_prefixes,0);
#
# set paranoid to true if the regions are to be checked 
# after each step of the algorithm
#
paranoid:=false;
#
# compute the length of d_lambda according to the formula
#
d_lambda_length:=function(p)
 local j,q;
 q:=conjugate_partition(p);
 return (1/2)*Sum([1..Length(q)],j->(j-1)*q[j]*(q[j]-1));
end;
#
# compute the length of w_lambda according to the formula
#
w_lambda_length:=function(p)
 local j,q,n;
 n:=Sum(p);
 q:=conjugate_partition(p);
 return (1/2)*n*(n+1)-(1/2)*Sum([1..Length(q)],j->j*q[j]*(q[j]+1));
end;
#
# functions used in the construction of d_lambda
# d_lambda is the permutation mapping the initial_d_tableau to the final_d_tableau
#
initial_d_tableau:=function(p)
 local i,j,k,n,t;
 t:=[];
 for i in [1..Length(p)] do
  n:=Sum([1..i-1],k->p[k]);
  Add(t,Reversed(List([1..p[i]],j->j+n)));
 od;
 return t;
end;
final_d_tableau:=function(p)
 local i,j,k,n,t,q;
 q:=conjugate_partition(p);
 t:=List([1..Length(p)],i->[]);
 j:=p[1];
 k:=1;
 while j >= 1 do
  i:=1;
  while i <= q[j] do
   Add(t[i],k);
   k:=k+1;
   i:=i+1;
  od;
  j:=j-1;
 od;
 t:=List(t,i->Reversed(i));
 return t;
end;
#
# check that the regions in the tableau when a position becomes active
# have the entries suggested by the algorithm
#
check_d_regions:=function(t,p)
 local i,j,l,l1,r1,r2,n;
 n:=Sum(List([1..Length(t)],i->Length(t[i])));
 Info(info_check_d_regions,1,"chk_d_regs: active position ",p);
 # region R1
 l:=[];
 j:=Length(t[1])+1;
 while j > p[2]+1 do
  j:=j-1;
  i:=1;
  while i<=Length(t) and IsBound(t[i][j]) do
   Add(l,t[i][j]);
   i:=i+1;
  od;
 od;
 for i in [1..p[1]-1] do
  Add(l,t[i][p[2]]);
 od;
 r1:=Length(l);
 if l <> List([1..Length(l)]) then
  Print("\nR1 improperly filled\n");
  return false;
 else
  Info(info_check_d_regions,2,"chk_d_regs: region R1 completed (r1=",r1,")");
 fi;
 # region R2
 l:=[];
 for i in [1..p[1]-1] do
  Append(l,Reversed(List([1..p[2]-1],j->t[i][j])));
 od;
 r2:=Length(l);
 l1:=List([1..Length(l)+1],j->j+r1);
 Unbind(l1[Position(l1,t[p[1]][p[2]])]);
 l1:=Compacted(l1);
 if l <> l1 then
  Print("\nR2 improperly filled\n");
  return false;
 else
  Info(info_check_d_regions,2,"chk_d_regs: region R2 completed (r2=",r2,")");
 fi;
 # region R3
 l:=[];
 for i in [p[1]..Length(t)] do
  if i = p[1] then
   Append(l,Reversed(List([1..p[2]-1],j->t[i][j])));
  elif IsBound(t[i][p[2]]) then
   Append(l,Reversed(List([1..p[2]],j->t[i][j])));
  else
   Append(l,Reversed(List([1..Length(t[i])],j->t[i][j])));
  fi;
 od;
 l1:=List([1..Length(l)],j->j+r1+r2+1);
 if l <> l1 then
  Print("\nR3 improperly filled\n");
  return false;
 else
  Info(info_check_d_regions,2,"chk_d_regs: region R3 completed (r3=",n-r1-r2-1,")");
 fi;
 return true;
end;
#
# compute the word corresponding to d_lambda as determined by the algorithm
#
d_lambda_word:=function(p)
 local i,j,i1,j1,t,w,more,dlen,s,s0;
 Info(info_d_lambda,1,"computing d_lambda for partition ",p);
 t:=initial_d_tableau(p);
 if InfoLevel(info_d_lambda) > 2 then
  print_tableau(t);
  Print("\n\n");
 fi;
 j:=Length(t[1])+1;
 s:=0;
 w:=[];
 while j > 1 do
  j:=j-1;
  i:=1;
  while i<=Length(t) and IsBound(t[i][j]) do
   # [i,j] is now the active position
   s0:=s;
   if check_d_regions(t,[i,j]) then
    more:=true;
    while more do
     more:=false;
     for i1 in [1..i-1] do
      for j1 in [1..j-1] do
       if t[i1][j1] = t[i][j]-1 then
        Add(w,t[i1][j1]);
        s:=s+1;
        swap_tableau_entries(t,[i,j],[i1,j1]);
        # if paranoid, check that the regions are OK after each swap
        if paranoid then
         check_d_regions(t,[i,j]);
        fi;
        more:=true;
       fi;
      od;
     od;
    od;
    Info(info_d_lambda,2,"length of factor = ",s-s0," while active position is ",[i,j]);
    if InfoLevel(info_d_lambda) > 2 then
     print_tableau(t);
     Print("\n\n");
    fi;
   fi;
   i:=i+1;
  od; 
 od;
 dlen:=d_lambda_length(p);
 if dlen <> s then
  Print("\nerror: computed length (",s,") <> expected length (",dlen,")");
 fi;
 Info(info_d_lambda,1,"computed length=",s);
 Info(info_d_lambda,1,"expected length=",dlen);
 return w;
end;
#
# functions used in the construction of w_lambda
# w_lambda is the permutation mapping the initial_w_tableau to the final_w_tableau
#
initial_w_tableau:=function(p)
 local i,j,k,n,t;
 t:=[];
 for i in [1..Length(p)] do
  n:=Sum([1..i-1],k->p[k]);
  Add(t,List([1..p[i]],j->j+n));
 od;
 return t;
end;
final_w_tableau:=function(p)
 local i,j,k,n,t,q;
 q:=conjugate_partition(p);
 t:=List([1..Length(p)],i->[]);
 j:=1;
 k:=1;
 while j <= p[1] do
  i:=1;
  while i <= q[j] do
   Add(t[i],k);
   k:=k+1;
   i:=i+1;
  od;
  j:=j+1;
 od;
 return t;
end;
#
# check that the regions in the tableau when a position becomes active
# have the entries suggested by the algorithm
#
check_w_regions:=function(t,p)
 local i,j,l,l1,r1,r2,n;
 n:=Sum(List([1..Length(t)],i->Length(t[i])));
 Info(info_check_w_regions,1,"chk_w_regs: active position ",p);
 # region R1
 l:=[];
 j:=0;
 while j < p[2]-1 do
  j:=j+1;
  i:=1;
  while i<=Length(t) and IsBound(t[i][j]) do
   Add(l,t[i][j]);
   i:=i+1;
  od;
 od;
 for i in [1..p[1]-1] do
  Add(l,t[i][p[2]]);
 od;
 r1:=Length(l);
 l1:=List([1..Length(l)]);
 if l <> l1 then
  Print("\nR1 improperly filled\n");
  return false;
 else
  Info(info_check_w_regions,2,"chk_w_regs: region R1 completed (r1=",r1,")");
 fi;
 # region R2
 l:=[];
 for i in [1..p[1]-1] do
  Append(l,List([p[2]+1..Length(t[i])],j->t[i][j]));
 od;
 r2:=Length(l);
 l1:=List([1..Length(l)+1],j->j+r1);
 Unbind(l1[Position(l1,t[p[1]][p[2]])]);
 l1:=Compacted(l1);
 if l <> l1 then
  Print("\nR2 improperly filled\n");
  return false;
 else
  Info(info_check_w_regions,2,"chk_w_regs: region R2 completed (r2=",r2,")");
 fi;
 # region R3
 l:=[];
 for i in [p[1]..Length(t)] do
  if i = p[1] then
   Append(l,List([p[2]+1..Length(t[i])],j->t[i][j]));
  elif IsBound(t[i][p[2]]) then
   Append(l,List([p[2]..Length(t[i])],j->t[i][j]));
  fi;
 od;
 l1:=List([1..Length(l)],j->j+r1+r2+1);
 if l <> l1 then
  Print("\nR3 improperly filled\n");
  return false;
 else
  Info(info_check_w_regions,2,"chk_w_regs: region R3 completed (r3=",n-r1-r2-1,")");
 fi;
 return true;
end;
#
# compute the word corresponding to w_lambda as determined by the algorithm
#
w_lambda_word:=function(p)
 local i,j,i1,j1,t,w,more,dlen,s,s0;
 Info(info_w_lambda,1,"computing w_lambda for partition ",p);
 t:=initial_w_tableau(p);
 if InfoLevel(info_w_lambda) > 2 then
  print_tableau(t);
  Print("\n\n");
 fi;
 j:=0;
 s:=0;
 w:=[];
 while j < Length(t[1]) do
  j:=j+1;
  i:=1;
  while i<=Length(t) and IsBound(t[i][j]) do
   # [i,j] is now the active position
   s0:=s;
   if check_w_regions(t,[i,j]) then
    more:=true;
    while more do
     more:=false;
     for i1 in [1..i-1] do
      for j1 in [j+1..p[i1]] do
       if t[i1][j1] = t[i][j]-1 then
        Add(w,t[i1][j1]);
        s:=s+1;
        swap_tableau_entries(t,[i,j],[i1,j1]);
        # if paranoid, check that the regions are OK after each swap
        if paranoid then
         check_w_regions(t,[i,j]);
        fi;
        more:=true;
       fi;
      od;
     od;
    od;
    Info(info_w_lambda,2,"length of factor = ",s-s0," while active position is ",[i,j]);
    if InfoLevel(info_w_lambda) > 2 then
     print_tableau(t);
     Print("\n\n");
    fi;
   fi;
   i:=i+1;
  od; 
 od;
 dlen:=w_lambda_length(p);
 if dlen <> s then
  Print("\nerror: computed length (",s,") <> expected length (",dlen,")");
 fi;
 Info(info_w_lambda,1,"computed length=",s);
 Info(info_w_lambda,1,"expected length=",dlen);
 return w;
end;
#
# compute the prefixes of the word corresponding to w_lambda
# these correspond to the standard tableaux of shape lambda
#
w_lambda_prefixes:=function(p)
 local i,j,e0,e1,i0,j0,i1,j1,k,l,t,t1,t_ind,w,w1,n,pos,
  new,new_pref,recent,recent_pref,level,std_tabs,w_pref;
 Info(info_w_lambda_prefixes,1,"computing prefixes of w_lambda for partition ",p);
 n:=Sum(p);
 t:=initial_w_tableau(p);
 # list the positions of a tableau of shape lambda
 pos:=[];
 for i in [1..Length(t)] do
  for j in [1..Length(t[i])] do
   Add(pos,[i,j]);
  od;
 od;
 std_tabs:=[];
 w_pref:=[];
 recent:=[StructuralCopy(t)];
 recent_pref:=[[]];
 level:=0;
 while Length(recent) > 0 do
  new:=[];
  new_pref:=[];
  for t_ind in [1..Length(recent)] do
   t:=recent[t_ind];
   w:=recent_pref[t_ind];
   # if the k-th and l-th entries of t are consecutive and if pos[k]
   # is to the left and below pos[l], we get another standard tableau
   # by interchanging them
   for k in [1..n-1] do
    i0:=pos[k][1]; j0:=pos[k][2]; e0:=t[i0][j0];
    for l in [k+1..n] do
     i1:=pos[l][1]; j1:=pos[l][2]; e1:=t[i1][j1];
     if e1 = e0+1 and i1 > i0 and j1 < j0 then
      t1:=StructuralCopy(t);
      t1[i0][j0]:=e1;
      t1[i1][j1]:=e0;
      if not (t1 in new) then
       Add(new,t1);
       w1:=StructuralCopy(w);
       Add(w1,e0);
       Add(new_pref,w1);
      fi;
     fi;
    od;
   od;
  od;
  Info(info_w_lambda_prefixes,2,Length(recent_pref)," prefixes added at level ",level);
  if InfoLevel(info_w_lambda_prefixes) > 2 then
   for w in recent_pref do
    Print("\n",w);
   od;
   Print("\n");
  fi;
  Info(info_w_lambda_prefixes,4,Length(recent)," standard tableaux added at level ",level);
  if InfoLevel(info_w_lambda_prefixes) > 4 then
   for t in recent do
    print_tableau(t);
    Print("\n\n");
   od;
  fi;
  Append(std_tabs,recent);
  Append(w_pref,recent_pref);
  recent:=StructuralCopy(new);
  recent_pref:=StructuralCopy(new_pref);
  level:=level+1;
 od;
 Info(info_w_lambda_prefixes,1,"number of prefixes=",Length(w_pref));
 Info(info_w_lambda_prefixes,3,"number of standard tableaux=",Length(std_tabs));
 # Info(info_w_lambda_prefixes,1,"expected length=",dlen);
 return w_pref;
end;
#
# compute the prefixes of the word corresponding to d_lambda
# these correspond to certain standard tableaux of shape lambda
#
d_lambda_prefixes:=function(p)
 local i,j,e0,e1,i0,j0,i1,j1,k,l,t,t1,t_ind,w,w1,n,pos,
  new,new_pref,recent,recent_pref,level,std_tabs,d_pref;
 Info(info_d_lambda_prefixes,1,"computing prefixes of d_lambda for partition ",p);
 n:=Sum(p);
 t:=initial_d_tableau(p);
 # list the positions of a tableau of shape lambda
 pos:=[];
 for i in [1..Length(t)] do
  for j in Reversed([1..Length(t[i])]) do
   Add(pos,[i,j]);
  od;
 od;
 std_tabs:=[];
 d_pref:=[];
 recent:=[StructuralCopy(t)];
 recent_pref:=[[]];
 level:=0;
 while Length(recent) > 0 do
  new:=[];
  new_pref:=[];
  for t_ind in [1..Length(recent)] do
   t:=recent[t_ind];
   w:=recent_pref[t_ind];
   # if the k-th and l-th entries of t are consecutive and if pos[k]
   # is to the left and below pos[l], we get another standard tableau
   # by interchanging them
   for k in [1..n-1] do
    i0:=pos[k][1]; j0:=pos[k][2]; e0:=t[i0][j0];
    for l in [k+1..n] do
     i1:=pos[l][1]; j1:=pos[l][2]; e1:=t[i1][j1];
     if e1 = e0+1 and i1 > i0 and j1 > j0 then
      t1:=StructuralCopy(t);
      t1[i0][j0]:=e1;
      t1[i1][j1]:=e0;
      if not (t1 in new) then
       Add(new,t1);
       w1:=StructuralCopy(w);
       Add(w1,e0);
       Add(new_pref,w1);
      fi;
     fi;
    od;
   od;
  od;
  Info(info_d_lambda_prefixes,2,Length(recent_pref)," prefixes added at level ",level);
  if InfoLevel(info_d_lambda_prefixes) > 2 then
   for w in recent_pref do
    Print("\n",w);
   od;
   Print("\n");
  fi;
  Info(info_d_lambda_prefixes,4,Length(recent)," standard tableaux added at level ",level);
  if InfoLevel(info_d_lambda_prefixes) > 4 then
   for t in recent do
    print_tableau(t);
    Print("\n\n");
   od;
  fi;
  Append(std_tabs,recent);
  Append(d_pref,recent_pref);
  recent:=StructuralCopy(new);
  recent_pref:=StructuralCopy(new_pref);
  level:=level+1;
 od;
 Info(info_d_lambda_prefixes,1,"number of prefixes=",Length(d_pref));
 Info(info_d_lambda_prefixes,3,"number of special standard tableaux=",Length(std_tabs));
 return d_pref;
end;
#
# the longest word in W_{J(lambda)} where lambda is a partition
#
w_longest:=function(lambda)
 local i,j,w,k0,k1;
 w:=[];
 k1:=0;
 for i in [1..Length(lambda)] do
  k0:=k1+1;
  k1:=k0+lambda[i]-1;
  # the longest word in the generators s_k0, ... , s_{k1-1} 
  for j in Reversed(List([k0..k1-1])) do
   Append(w,List([k0..j]));
  od;
 od;
 return w;
end;
