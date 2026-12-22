---------------------------- MODULE AnnotInstNamed ----------------------------
\* A named instance of an annotated module: refused.
VARIABLE x
I == INSTANCE AnnotInstM
Init == I!Init
Next == I!Next
===============================================================================
