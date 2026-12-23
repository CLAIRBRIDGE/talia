import defaultMdxComponents from 'fumadocs-ui/mdx';
import type { MDXComponents } from 'mdx/types';
import { ArchitectureIshikawaFigure } from '@/components/docs/architecture-ishikawa-figure';
import {
  ExplicitVsSymbolicFigure,
  LiftStateGraphFigure,
  PropertyKindsFigure,
  StateReductionFigure,
  StepInvariantFigure,
  TemporalPatternsFigure,
} from '@/components/docs/checking-figures';
import { Compare } from '@/components/docs/compare';
import {
  EnabledActionFigure,
  FairnessLassoFigure,
  InfiniteBehaviorStrip,
  LockContentionStrip,
  StutterRunStrip,
} from '@/components/docs/fairness-lasso-figure';
import {
  ActionStepFigure,
  ConstraintStoppedFigure,
  DerivedExpansionFigure,
  ExpressionLevelsFigure,
  InstanceKindsFigure,
  MappedAssertFigure,
  ModelAnatomyFigure,
  ProcessDesugarFigure,
  RecursionRulesFigure,
  RefinementTimelineFigure,
  ViewSafetyFigure,
} from '@/components/docs/language-figures';
import { LiveModel, OrderLifecycleFigure } from '@/components/docs/live-model';
import {
  FingerprintExactFigure,
  LivenessPassFigure,
  MemorySpillFigure,
  NativeEngineFigure,
} from '@/components/docs/native-engine-figure';
import { PullRequestFigure } from '@/components/docs/pull-request-figure';
import {
  CertificationPipelineFigure,
  GraphEncodingFigure,
  GraphTreeDirectionFigure,
  ImportParityFigure,
  LassoAnatomyFigure,
  LayoutAnatomyFigure,
  MemoryThresholdsFigure,
  ReleaseFlowFigure,
} from '@/components/docs/reference-figures';
import { RefinementStatesFigure } from '@/components/docs/refinement-states';
import { BoundedLassoFigure, BoundedVsInductiveFigure } from '@/components/docs/symbolic-figures';
import { TicketCompare } from '@/components/docs/ticket-compare';
import { TicketStates } from '@/components/docs/ticket-states';
import { WhyModelFigure } from '@/components/docs/why-model-figure';
import { WorkbenchShot } from '@/components/docs/workbench-shot';

export function getMDXComponents(components?: MDXComponents) {
  return {
    ...defaultMdxComponents,
    // Figures used by .mdx docs pages (docs/learn/*.mdx), by name, so a page needs no import.
    WhyModelFigure,
    // Every reachable state of the two ticket models (docs/learn/why-talia.mdx).
    TicketStates,
    TicketCompare,
    // TikZ-style schematics for Engines, Fairness, and Symbolic checking.
    NativeEngineFigure,
    FingerprintExactFigure,
    MemorySpillFigure,
    LivenessPassFigure,
    InfiniteBehaviorStrip,
    StutterRunStrip,
    LockContentionStrip,
    FairnessLassoFigure,
    EnabledActionFigure,
    BoundedVsInductiveFigure,
    BoundedLassoFigure,
    ExplicitVsSymbolicFigure,
    PropertyKindsFigure,
    StepInvariantFigure,
    TemporalPatternsFigure,
    LiftStateGraphFigure,
    StateReductionFigure,
    ModelAnatomyFigure,
    ExpressionLevelsFigure,
    DerivedExpansionFigure,
    InstanceKindsFigure,
    ActionStepFigure,
    ProcessDesugarFigure,
    ConstraintStoppedFigure,
    ViewSafetyFigure,
    MappedAssertFigure,
    RecursionRulesFigure,
    RefinementStatesFigure,
    RefinementTimelineFigure,
    OrderLifecycleFigure,
    LassoAnatomyFigure,
    MemoryThresholdsFigure,
    CertificationPipelineFigure,
    LayoutAnatomyFigure,
    ImportParityFigure,
    GraphEncodingFigure,
    GraphTreeDirectionFigure,
    ReleaseFlowFigure,
    PullRequestFigure,
    // Two languages side by side (docs/learn/migrate.mdx).
    Compare,
    // A Talia model drawn live by the site's wasm (lib/docs-models/).
    LiveModel,
    // Theme-matched captures of the talia serve workbench (docs/learn/use-the-workbench.mdx).
    WorkbenchShot,
    // Subsystem Ishikawa diagram (docs/development/architecture.mdx).
    ArchitectureIshikawaFigure,
    ...components,
  } satisfies MDXComponents;
}

export const useMDXComponents = getMDXComponents;

declare global {
  type MDXProvidedComponents = ReturnType<typeof getMDXComponents>;
}
