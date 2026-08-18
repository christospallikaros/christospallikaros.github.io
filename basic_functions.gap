################################################################################
#
# this file contains some basic functions concerning strings, permutations,
# partitions and tableaux which are used by the functions in the file 
# "word_functions.gap" which illustrate the algorithms determining d_lambda 
# and w_lambda described in the paper
#
# "On subsequences and certain elements which determine various cells in $S_n$"
# by T.P. McDonough (tpd@aber.ac.uk) and C.A. Pallikaros (pallikar@ucy.ac.cy)
#
# the basic functions are also required for the computations contained in the
# file  "word_programs.gap"
#
#########################################################################################
#
# string functions
#
#
# simple formatting of a list of positive integers as a string
#
print_as_string:=function(l)
 local x;
 Print(Concatenation(List(l,x->String(x,3))));
end;
#########################################################################################
#
# permutation functions
#
# determine the length of the permutation when the symmetric group
# is considered as a Coxeter group with Coxeter generating set (i,i+1), i=1,...,n-1
#
length:=function(p)
 local i,j,l,n;
 l:=0;
 n:=LargestMovedPoint(p);
 for i in [1..n-1] do
  for j in [i+1..n] do
   if i^p > j^p then
    l:=l+1;
   fi;
  od;
 od;
 return l;
end;
#
# determine if the permutation e is a prefix of the permutation w
# with respect to the Coxeter generators  (i,i+1), i=1,...,n-1
#
is_prefix:=function(e,w)
 if length(e)+length(e^-1*w)=length(w) then
  return true;
 else
  return false;
 fi;
end;
#########################################################################################
#
# partition functions
#
#
# write a partition as a string a^b.c^d... where a,c,... are increasing natural numbers
# and b,d,... are natural numbers. ^1 is omitted if it occurs.
# 
tidy_partition:=function(pn)
 local i,l,r,s,t,str;
 l:=[];
 if Length(pn) = 0 then
  return "";
 elif Length(pn) = 1 then
  return String(pn[1]);
 fi;
 r:=pn[1];
 s:=1;
 for i in [2..Length(pn)] do
  if pn[i] = r then
   s:=s+1;
  else
   Add(l,[r,s]);
   r:=pn[i];
   s:=1;
  fi;
 od;
 Add(l,[r,s]);
 str:="";
 for i in [1..Length(l)] do
  str:=Concatenation(str,String(l[i][1]));
  if l[i][2] > 1 then 
   str:=Concatenation(str,"^",String(l[i][2]));
  fi;
  if i < Length(l) then
   str:=Concatenation(str,".");
  fi;
 od;
 return str;
end;
#
# compute the conjugate partition of a partition
#
conjugate_partition:=function(pn)
 local i,j,l;
 # Print("\n",pn,"\n");
 l:=List([1..pn[1]],i->1);
 # Print("\n",l,"\n");
 if Length(pn) > 1 then
  for i in [2..Length(pn)] do
   for j in [1..pn[i]] do
    l[j]:=l[j]+1;
   od;
  od;
 fi;
 return l;
end;
#
# produces the next partition of n following a given one p in a standard enumeration
# if p[1]=-1, the first partition [n] is returned
# the last partition is [1,1,...,1]
# if p is the last partition, the return value is fail
#
partition_next:=function(p,n)
 local i,j,q,r,s;
 if p[1] = -1 then
  return [n];
 elif p[1] = 1 then
  return fail; # we have reached the last partition
 else
  for i in Reversed([1..Length(p)]) do
   if p[i] > 1 then
    q:=List([1..i-1],j->p[j]);
    r:=n-Sum(q);
    s:=p[i]-1;
    Append(q,List([1..QuoInt(r,s)],j->s));
    s:=RemInt(r,p[i]-1);
    if s > 0 then
     Add(q,s);
    fi;
    return q;
   fi;
  od; 
 fi;
end;
#########################################################################################
#
# tableau functions
#
 hook_tableau:=function(lambda)
  local i,j,c;
  c:=conjugate_partition(lambda);
  return List([1..Length(lambda)],i->List([1..lambda[i]],j->lambda[i]-j+c[j]-i+1));
 end;
#
# compute the number of standard tableaux of shape lambda
# using the hook formula
#
 number_of_standard_tableaux:=function(lambda)
  local n,p,t;
  t:=hook_tableau(lambda);
  n:=Sum(lambda);
  p:=Product([1..Length(t)],i->Product(t[i]));
  return Factorial(n)/p;
 end;
# d_tableau:=function(lambda)
#  local i,j,k,t;
#  t:=List([1..Length(lambda)],i->List([1..lambda[i]],j->0));
#  j:=Length(t[1])+1;
#  k:=1;
#  while j > 1 do
#   j:=j-1;
#   i:=1;
#   while i <= Length(t) and IsBound(t[i][j]) do
#    t[i][j]:=k;
#    k:=k+1;
#    i:=i+1;
#   od;
#  od;
#  return t;
# end;
# w_tableau:=function(lambda)
#  local i,j,k,t;
#  t:=List([1..Length(lambda)],i->List([1..lambda[i]],j->0));
#  j:=0;
#  k:=1;
#  for j in [1..Length(t[1])] do
#   i:=1;
#   while i <= Length(t) and IsBound(t[i][j]) do
#    t[i][j]:=k;
#    k:=k+1;
#    i:=i+1;
#   od;
#  od;
#  return t;
# end;
#
# print a tableau neatly
#
print_tableau:=function(t)
 local row;
 for row in t do
  Print("\n");
  print_as_string(row);
 od;
end;
#
# change a single entry of a tableau
#
adjust_tableau:=function(t,i,j,e)
 t[i][j]:=e;
end;
#
# obtain the permutation which maps a given tableau (s) to a tableau (t) of the same shape
# it is checked that all entries in each tableau are different and the same set of entries
# occurs in both tableaux
#
tableaux_perm:=function(s,t)
 local i,ls,lt,ss,st,n;
 if Length(s) <> Length(t) then
  return fail;
 fi;
 for i in [1..Length(s)] do
  if Length(s[i]) <> Length(t[i]) then
   return fail;
  fi;
 od;
 ls:=[];
 lt:=[];
 for i in [1..Length(s)] do 
  Append(ls,s[i]);
  Append(lt,t[i]);
 od;
 n:=Length(ls);
 ss:=Set(ls);
 st:=Set(lt);
 if Size(ls) <> n or ss <> st then
  return fail;
 fi;
 return MappingPermListList(ls,lt);
end;
#
# swap_tableau_entries: the entries in positions p and q of the tableau t are swapped
#
swap_tableau_entries:=function(t,p,q)
 local s;
 s:=t[p[1]][p[2]];
 t[p[1]][p[2]]:=t[q[1]][q[2]];
 t[q[1]][q[2]]:=s;
end;
