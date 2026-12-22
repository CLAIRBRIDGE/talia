---- MODULE InstanceCeiling ----
VARIABLE x
I == INSTANCE InstanceCeilingTarget WITH C <- x
Init == x = 0
Next == UNCHANGED x
Inv == x = 0
====
