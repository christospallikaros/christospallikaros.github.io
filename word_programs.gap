################################################################################
#
# this file contains some computations which use the functions in the file
# "word_functions.gap" which illustrate the algorithms determining d_lambda
# and w_lambda which are described in the paper
#
# "On subsequences and certain elements which determine various cells in $S_n$"
# by T.P. McDonough (tpd@aber.ac.uk) and C.A. Pallikaros (pallikar@ucy.ac.cy)
#
# some basic functions required are contained in the associated file 
# "basic_routines.gap"
#
Read("basic_functions.gap");
Read("word_functions.gap");
#
# determine which examples are done
#
single_d_computation:=false;;
single_w_computation:=false;;
multiple_d_computation:=false;;
multiple_w_computation:=false;;
computing_prefix_numbers:=false;;
computing_w_prefixes:=false;;
computing_d_prefixes:=false;;
checking_d_prefix_numbers:=false;;
computing_cells:=true;;
#
# set level to 0 for no diagnostic output
# set level to 1, 2 or 3 for increasing levels of diagnostic output
# any changes must be made after the "word_functions.gap" file is read.
#
SetInfoLevel(info_check_d_regions,0);
SetInfoLevel(info_d_lambda,0);
SetInfoLevel(info_check_w_regions,0);
SetInfoLevel(info_w_lambda,0);
SetInfoLevel(info_w_lambda_prefixes,0);
SetInfoLevel(info_d_lambda_prefixes,0);
#
# set paranoid to 
# (i) true if the regions are to be checked after each step of the algorithm,
# (ii) false if the regions are to be checked when the active position changes.
#
paranoid:=true;
#
# single computations
#
# compute d_lambda for a single partition
#
if single_d_computation then
 p:=[4,3,3];
 w:=d_lambda_word(p);
 Print("\nd_lambda=",w);
 Print("\ninitial tableau");
 it:=initial_d_tableau(p);
 print_tableau(it);
 Print("\nfinal tableau");
 ft:=final_d_tableau(p);
 print_tableau(ft);
 Print("\n");
 tp:=tableaux_perm(it,ft);
 Print("\nd_lambda=",tp);
 if Length(w)=0 and tp=() or tp = Product(w,i->(i,i+1)) then
  Print("\nword = perm");
 else
  Print("\nword <> perm");
 fi;
fi;
#
# compute w_lambda for a single partition
#
if single_w_computation then
 p:=[4,3,3];
 w:=w_lambda_word(p);
 Print("\nw_lambda=",w);
 Print("\ninitial tableau");
 it:=initial_w_tableau(p);
 print_tableau(it);
 Print("\nfinal tableau");
 ft:=final_w_tableau(p);
 print_tableau(ft);
 Print("\n");
 tp:=tableaux_perm(it,ft);
 Print("\nw_lambda=",tp);
 if Length(w)=0 and tp=() or tp = Product(w,i->(i,i+1)) then
  Print("\nword = perm");
 else
  Print("\nword <> perm");
 fi;
fi;
#
# multiple computations
#
# compute d_lambda for all partitions of a given number n
#
if multiple_d_computation then
 n:=19;
 p:=[-1]; # ensure that the next partition is the first partition
 while p <> fail do
  p:=partition_next(p,n);
  if p <> fail then
   w:=d_lambda_word(p);
   Print("\nd_lambda(",p,")=",w);
   Print("\ninitial tableau");
   it:=initial_d_tableau(p);
   print_tableau(it);
   Print("\nfinal tableau");
   ft:=final_d_tableau(p);
   print_tableau(ft);
   tp:=tableaux_perm(it,ft);
   Print("\nd_lambda(",p,")=",tp);
   if Length(w)=0 and tp=() or tp = Product(w,i->(i,i+1)) then
    Print("\nword = perm");
   else
    Print("\nword <> perm");
   fi;
   Print("\n-------------");
  fi;
 od;
fi;
#
# compute d_lambda for all partitions of a given number n
#
if multiple_w_computation then
 n:=19;
 p:=[-1]; # ensure that the next partition is the first partition
 while p <> fail do
  p:=partition_next(p,n);
  if p <> fail then
   w:=w_lambda_word(p);
   Print("\nw_lambda(",p,")=",w);
   Print("\ninitial tableau");
   it:=initial_w_tableau(p);
   print_tableau(it);
   Print("\nfinal tableau");
   ft:=final_w_tableau(p);
   print_tableau(ft);
   tp:=tableaux_perm(it,ft);
   Print("\nw_lambda(",p,")=",tp);
   if Length(w) = 0 and tp = () or tp = Product(w,i->(i,i+1)) then
    Print("\nword = perm");
   else
    Print("\nword <> perm");
   fi;
   Print("\n-------------");
  fi;
 od;
fi;
#
# compute the number of prefixes of d_lambda for each partition of n
# compare this number with the number of partitions and the number of standard tableaux
#
if computing_prefix_numbers then
 Print("\nn, number of partitions, number of d-prefixes, number of standard tableaux");
 for n in [3..7] do
  g:=SymmetricGroup(n);
  sz:=Size(g);
  Print("\n",n,", ");
  num_part:=0;
  num_prefix_d:=0;
  num_prefix_w:=0;
  for lambda in Partitions(n) do
   num_part:=num_part+1;
   d_lambda_w:=d_lambda_word(lambda);
   if Length(d_lambda_w) = 0 then
    d_lambda:=();
   else
    d_lambda:=Product(d_lambda_w,i->(i,i+1));
   fi;
   w_lambda_w:=w_lambda_word(lambda);
   if Length(w_lambda_w) = 0 then
    w_lambda:=();
   else
    w_lambda:=Product(w_lambda_w,i->(i,i+1));
   fi;
   for elt in g do
    if is_prefix(elt,d_lambda) then
     num_prefix_d:=num_prefix_d+1;
     num_prefix_w:=num_prefix_w+1;
    elif is_prefix(elt,w_lambda) then
     num_prefix_w:=num_prefix_w+1;
    fi;
   od;
  od;
  Print(num_part,", ",num_prefix_d,", ",num_prefix_w);
 od;
fi;
#
# computing all prefixes of w_lambda for a given lambda
#
if computing_w_prefixes then
 lambda:=[5,2,1,1];
 Print("\nprefixes of w_lambda, lambda=",lambda,"\n");
 w_prefixes:=w_lambda_prefixes(lambda);
 for prefix in w_prefixes do
  Print("\n",prefix);
 od;
 Print("\nnumber of prefixes found is ",Length(w_prefixes));
 Print("\nnumber of standard tableaux of shape ",lambda,
   " is ",number_of_standard_tableaux(lambda),"\n");
 # a crude check
 w_lambda_w:=w_lambda_word(lambda);
 w_lambda:=Product(w_lambda_w,i->(i,i+1));
 are_prefixes:=true;
 for prefix in w_prefixes do
  if Length(prefix) = 0 then
   perm:=();
  else
   perm:=Product(prefix,i->(i,i+1));
  fi;
  if not is_prefix(perm,w_lambda) then
   Print("\nnon-prefix ",prefix);
   are_prefixes:=false;
  fi;
 od;
 if are_prefixes then
  Print("\nall words found are prefixes of w_lambda\n");
 fi;
fi;
#
# computing all prefixes of d_lambda for a given lambda
#
if computing_d_prefixes then
 lambda:=[4,3,3,1];
 Print("\nprefixes of d_lambda, lambda=",lambda,"\n");
 d_prefixes:=d_lambda_prefixes(lambda);
 for prefix in d_prefixes do
  Print("\n",prefix);
 od;
 Print("\nnumber of prefixes found is ",Length(d_prefixes));
 Print("\nnumber of standard tableaux of shape ",lambda,
   " is ",number_of_standard_tableaux(lambda),"\n");
 # a crude check
 d_lambda_w:=d_lambda_word(lambda);
 d_lambda:=Product(d_lambda_w,i->(i,i+1));
 are_prefixes:=true;
 for prefix in d_prefixes do
  if Length(prefix) = 0 then
   perm:=();
  else
   perm:=Product(prefix,i->(i,i+1));
  fi;
  if not is_prefix(perm,d_lambda) then
   Print("\nnon-prefix ",prefix);
   are_prefixes:=false;
  fi;
 od;
 if are_prefixes then
  Print("\nall words found are prefixes of d_lambda\n");
 fi;
fi;
#
# check on computation of number of prefixes of d_lambda
#
if checking_d_prefix_numbers then
 for n in [3..8] do
  g:=SymmetricGroup(n);
  sz:=Size(g);
  Print("\n==========================================================================");
  Print("\npartition, number of d-prefixes, number of w-prefixes");
  num_part:=0;
  num_prefix_d:=0;
  num_prefix_w:=0;
  for lambda in Partitions(n) do
   num_part:=num_part+1;
   num_prefix_d0:=0;
   num_prefix_w0:=0;
   num_prefix_d1:=Length(d_lambda_prefixes(lambda));
   num_prefix_w1:=Length(w_lambda_prefixes(lambda));
   d_lambda_w:=d_lambda_word(lambda);
   if Length(d_lambda_w) = 0 then
    d_lambda:=();
   else
    d_lambda:=Product(d_lambda_w,i->(i,i+1));
   fi;
   w_lambda_w:=w_lambda_word(lambda);
   if Length(w_lambda_w) = 0 then
    w_lambda:=();
   else
    w_lambda:=Product(w_lambda_w,i->(i,i+1));
   fi;
   for elt in g do
    if is_prefix(elt,d_lambda) then
     num_prefix_d:=num_prefix_d+1;
     num_prefix_d0:=num_prefix_d0+1;
     num_prefix_w:=num_prefix_w+1;
     num_prefix_w0:=num_prefix_w0+1;
    elif is_prefix(elt,w_lambda) then
     num_prefix_w:=num_prefix_w+1;
     num_prefix_w0:=num_prefix_w0+1;
    fi;
   od;
   Print("\n",tidy_partition(lambda),", ");
   if num_prefix_d0 <> num_prefix_d1 then
    Print("d-prefix error, ");
   else
    Print(num_prefix_d1,", ");
   fi;
   if num_prefix_w0 <> num_prefix_w1 then
    Print("w-prefix error");
   else
    Print(num_prefix_w1);
   fi;
  od;
  Print("\n--------------------------------------------------------------------------");
  Print("\nn, number of partitions, number of d-prefixes, number of standard tableaux");
  Print("\n",n,", ");
  Print(num_part,", ",num_prefix_d,", ",num_prefix_w);
 od;
fi;
#
# computing the cells in the two-sided cell corresponding to the partition
# lambda which arise from theorem 4.4
#
if computing_cells then
 lambda := [1,1,1,1,1,1];
 w0:=w_longest(lambda);
 w_prefixes:=w_lambda_prefixes(lambda);
 num_prefix_w:=Length(w_prefixes);
 d_prefixes:=d_lambda_prefixes(lambda);
 num_prefix_d:=Length(d_prefixes);
 base_cell:=List(w_prefixes,x->Reversed(x));
 for word in base_cell do
  Append(word,w0);
 od;
 Print("\ndetermining ",num_prefix_d," of the ",num_prefix_w,
   " cells in the two-sided cell corresponding to ",lambda);
 for prefix in d_prefixes do
  cell:=StructuralCopy(base_cell);
  for word in cell do
   Append(word,prefix);
   l0:=Length(word);
   if l0 > 0 and length(Product(word,i->(i,i+1))) <> l0 then
    Print("\nerror in word length");
   fi;
  od;
  Print("\n",cell);
 od;
fi;
quit;
