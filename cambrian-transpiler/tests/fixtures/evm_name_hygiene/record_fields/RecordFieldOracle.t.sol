// Copyright (C) 2025-2026 The Cambrian Authors
// SPDX-License-Identifier: GPL-3.0-only

// Ported from cambrian-hardening `tests/solidity_record_field_hygiene.rs` (oracle unchanged; `IScoped.Data` is the layout of the renamed `LocalRow`).
pragma solidity ^0.8.24;
import {CambrianFactory} from "../src/_record_fields_project.sol";
interface IOriginal {
 struct Data {uint64 x;}
 function echo(Data calldata value) external view returns(Data memory);
}
interface IProbe {
 struct Data {uint64 x;uint64 y;uint64 z;}
 struct Envelope {Data value;}
 function make(uint64 a,uint64 b,uint64 c) external view returns(Data memory);
 function revise(Data calldata row,uint64 next) external view returns(Data memory);
 function read(Data calldata row) external view returns(uint64);
 function nested(Envelope calldata value) external view returns(uint64);
 function first(Data[] calldata rows) external view returns(uint64);
 function snapshot() external view returns(Data memory);
 function change(uint64 a,uint64 b,uint64 c) external;
}
interface IScoped {
 struct Data {uint8 x;uint8 y;}
 struct Lexical {uint64 x;uint64 y;uint64 z;}
 function revise(Data calldata row,uint8 next) external view returns(Data memory);
 function bytesEcho(Lexical calldata value) external view returns(Lexical memory);
}
contract RecordFieldOracle {
 function testIncidentAndUnequalOrdinals() public {
  CambrianFactory factory=new CambrianFactory();
  require(IOriginal(factory.deployOriginal()).echo(IOriginal.Data(71)).x==71,"incident value");
  IProbe probe=IProbe(factory.deployProbe());
  IProbe.Data memory row=probe.make(11,29,43);
  require(row.x==11 && row.y==29 && row.z==43,"field ordinals");
  require(probe.read(row)==1129,"record projection sentinel");
 }
 function testUpdatePreservesUnchangedFields() public {
  IProbe probe=IProbe((new CambrianFactory()).deployProbe());
  IProbe.Data memory row=probe.revise(IProbe.Data(11,29,43),83);
  require(row.x==83 && row.y==29 && row.z==43,"fresh update preserves siblings");
 }
 function testDefaultStorageAndMemberUpdate() public {
  IProbe probe=IProbe((new CambrianFactory()).deployProbe());
  IProbe.Data memory row=probe.snapshot();
  require(row.x==0 && row.y==0 && row.z==0,"record default");
  probe.change(11,29,43);row=probe.snapshot();
  require(row.x==11 && row.y==29 && row.z==43,"record member update");
 }
 function testScopedNestedAndVectorPaths() public {
  CambrianFactory factory=new CambrianFactory();IProbe probe=IProbe(factory.deployProbe());
  IScoped scoped=IScoped(factory.deployScoped());
  IScoped.Data memory local=scoped.revise(IScoped.Data(5,13),9);
  require(local.x==9 && local.y==13,"local declaration widths");
  IScoped.Lexical memory lexical=scoped.bytesEcho(IScoped.Lexical(5,13,17));
  require(lexical.x==5 && lexical.y==13 && lexical.z==17,"target type tokens are not source field names");
  require(probe.nested(IProbe.Envelope(IProbe.Data(11,29,43)))==11,"nested record path");
  IProbe.Data[] memory rows=new IProbe.Data[](2);rows[0]=IProbe.Data(11,29,43);rows[1]=IProbe.Data(83,97,101);
  require(probe.first(rows)==29,"indexed record path");
 }
}
