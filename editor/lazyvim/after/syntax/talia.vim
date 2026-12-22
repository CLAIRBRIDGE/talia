syntax match taliaBindingSeparator "\%(|\)\@<!|\%([|>]\|->\)\@!"
highlight default link taliaBindingSeparator Keyword

syntax match taliaMapFill "|->"
highlight default link taliaMapFill Special

syntax match taliaImplication "=>"
highlight default link taliaImplication Conditional
syntax match taliaEquivalence "<=>"
highlight default link taliaEquivalence Conditional

syntax clear taliaStateName
syntax match taliaStateName "\<[a-z][a-z0-9_]*\>" contained nextgroup=taliaDomain skipwhite
syntax match taliaDomain "\[[^]]*\]" contained contains=taliaRange,gleamNumber
highlight default link taliaDomain Type

syntax match taliaRange "\.\."
highlight default link taliaRange Operator

syntax keyword taliaSpecKeyword spec nextgroup=taliaSpecName skipwhite
syntax match taliaSpecName "\<[a-z][a-z0-9_]*\>" contained
highlight default link taliaSpecKeyword PreProc
highlight default link taliaSpecName Title

syntax keyword taliaScenarioKeyword scenario nextgroup=taliaScenarioName skipwhite
syntax match taliaScenarioName "\<[a-z][a-z0-9_]*\>" contained
highlight default link taliaScenarioKeyword PreProc
highlight default link taliaScenarioName Title

syntax keyword taliaParamKeyword param nextgroup=taliaParamName skipwhite
syntax match taliaParamName "\<[a-z][a-z0-9_]*\>" contained
highlight default link taliaParamKeyword Type
highlight default link taliaParamName Identifier

syntax keyword taliaUpdateKeyword update nextgroup=taliaUpdateName skipwhite
syntax match taliaUpdateName "\<[a-z][a-z0-9_]*\>" contained
highlight default link taliaUpdateKeyword Keyword
highlight default link taliaUpdateName Function
