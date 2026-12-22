if exists("b:current_syntax")
  finish
endif

runtime! syntax/gleam.vim

syntax keyword taliaStateKeyword state nextgroup=taliaStateName skipwhite
syntax match taliaStateName "\<[a-z][a-z0-9_]*\>" contained

syntax keyword taliaDerivedKeyword derived nextgroup=taliaDerivedName skipwhite
syntax match taliaDerivedName "\<[a-z][a-z0-9_]*\>" contained

syntax keyword taliaActionKeyword action nextgroup=taliaActionName skipwhite
syntax match taliaActionName "\<[a-z][a-z0-9_]*\>" contained
syntax keyword taliaEnvironmentKeyword env nextgroup=taliaActionKeyword skipwhite

syntax keyword taliaPropertyKeyword invariant temporal reach assume nextgroup=taliaPropertyName skipwhite
syntax match taliaPropertyName "\<[a-z][a-z0-9_]*\>" contained

" `process` is a keyword only at the start of a declaration.
syntax match taliaProcessKeyword "^\s*\%(pub\s\+\)\=\zs\<process\>\ze\s\+[A-Za-z_]"
" The start of the line is a look-behind: `process` is an item of its own, and after it a
" pattern with `^` and `\zs` is not tried again from the column of `tracks`.
syntax match taliaProcessClause "\%(^\s*\%(pub\s\+\)\=process\s[^{]\{-}\)\@<=\<tracks\>"
syntax match taliaProcessClause "\%(^\s*\%(pub\s\+\)\=process\s[^{]\{-}\<tracks\>[^{]\{-}\)\@<=\<start\>"

syntax keyword taliaBlock init step
syntax keyword taliaGuard require assert unreachable
syntax keyword taliaContract requires decreases
syntax keyword taliaChoice choose in for on
syntax keyword taliaQuantifier all any
syntax keyword taliaConditional if when else
syntax keyword taliaSetOperator notin
syntax match taliaSetOperator "\s\zs\%(union\|intersect\|subseteq\)\ze\s"
syntax match taliaSetOperator "\s\zs-\ze\s"
syntax match taliaArithmeticOperator "//"
syntax match taliaArithmeticOperator "\^"
syntax match taliaComment "#.*$"
syntax match taliaPick "\<pick\>\ze\s\+[A-Za-z0-9_{(]"
syntax match taliaEnabled "\<enabled\>\ze\s\+[A-Za-z_]"
syntax keyword taliaTransition next
syntax keyword taliaTemporal eventually always

syntax match taliaType "\<[A-Z][a-zA-Z0-9_]*\>"
syntax keyword taliaBoolean True False
syntax match taliaLabel "\<[a-z][a-z0-9_]*\ze\s*:"
syntax match taliaArrow "->"
syntax match taliaNot "!\ze[^=]"
syntax match taliaOptionOperator "??\|?"
syntax match taliaPrime "'"
syntax keyword taliaFairness fair strong
syntax keyword taliaSpecClause allow check constraint expect run symmetric refines view
syntax keyword taliaModuleKeyword use as pub inst maps
syntax match taliaSetFunction "\<set\.\zs\%(of\|empty\|insert\|contains\|is_empty\|range\|union\|intersect\|difference\|remove\|is_subset\|filter\|map\|size\|subsets\|pick\|to_list\|max\|min\)\>"
syntax match taliaListFunction "\<list\.\zs\%(of\|empty\|append\|concat\|first\|rest\|length\|is_empty\|contains\|filter\|map\|is_prefix\|is_strict_prefix\|remove_at\|remove_all\|longest_common_prefix\|to_set\|index_of\|rotate\|rotations\|lex_leq\|permutations\|bounded\|max\|min\)\>"
syntax match taliaOptionFunction "\<option\.\zs\%(unwrap_or\|has_value\|map\)\>"
syntax match taliaIntFunction "\<int\.\zs\%(abs\|div\|mod\|pow\)\>"

highlight default link taliaStateKeyword Type
highlight default link taliaStateName Identifier
highlight default link taliaDerivedKeyword Type
highlight default link taliaDerivedName Identifier
highlight default link taliaActionKeyword Keyword
highlight default link taliaActionName Function
highlight default link taliaEnvironmentKeyword Keyword
highlight default link taliaModuleKeyword Keyword
highlight default link taliaPropertyKeyword PreProc
highlight default link taliaPropertyName Title
highlight default link taliaProcessKeyword Keyword
highlight default link taliaProcessClause Keyword
highlight default link taliaBlock Keyword
highlight default link taliaGuard Conditional
highlight default link taliaContract Keyword
highlight default link taliaChoice Repeat
highlight default link taliaQuantifier Repeat
highlight default link taliaConditional Conditional
highlight default link taliaSetOperator Operator
highlight default link taliaArithmeticOperator Operator
highlight default link taliaComment Comment
highlight default link taliaPick Keyword
highlight default link taliaEnabled Keyword
highlight default link taliaTransition Special
highlight default link taliaTemporal Special
highlight default link taliaType Type
highlight default link taliaBoolean Boolean
highlight default link taliaLabel Identifier
highlight default link taliaArrow Operator
highlight default link taliaNot Operator
highlight default link taliaOptionOperator Operator
highlight default link taliaPrime Operator
highlight default link taliaFairness Special
highlight default link taliaSpecClause Keyword
highlight default link taliaSetFunction Function
highlight default link taliaListFunction Function
highlight default link taliaOptionFunction Function
highlight default link taliaIntFunction Function

let b:current_syntax = "talia"
