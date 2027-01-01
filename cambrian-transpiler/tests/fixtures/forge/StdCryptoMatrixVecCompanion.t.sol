// Copyright (C) 2025-2026 The Cambrian Authors
// SPDX-License-Identifier: GPL-3.0-only

pragma solidity ^0.8.24;

import "forge-std/Test.sol";
import "../src/_std-crypto-matrix-vec-companion_project.sol";

/// Test-only ABI observation: retain the actual source vector's length/bytes.
interface IStdCryptoMatrixVec {
    function runStdSha256() external returns (uint8[] memory);
    function runEvmSha256() external returns (uint256);
}
contract StdCryptoMatrixBytesView {
    IStdCryptoMatrixVec private immutable source;
    constructor(IStdCryptoMatrixVec actual) { source = actual; }
    function runStdSha256() external returns (bytes memory observed) {
        uint8[] memory actual = source.runStdSha256();
        require(actual.length == 32, "actual source digest has 32 elements");
        observed = new bytes(actual.length);
        for (uint256 i = 0; i < actual.length; ++i) observed[i] = bytes1(actual[i]);
    }
    function runEvmSha256() external returns (uint256) { return source.runEvmSha256(); }
}

/// T-STD-EVM-003: semantic gate for phase-1 `std::crypto` on EVM.
contract StdCryptoMatrixTest is Test {
    CambrianFactory internal factory;
    StdCryptoMatrixBytesView internal matrix;

    bytes internal constant ABC_SHA256 =
        hex"ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad";

    function setUp() public {
        factory = new CambrianFactory();
        matrix = new StdCryptoMatrixBytesView(IStdCryptoMatrixVec(factory.deployStdCryptoMatrix()));
    }

    function test_std_crypto_sha256_nist_abc() public {
        assertEq(matrix.runStdSha256(), ABC_SHA256);
    }

    function test_std_crypto_sha256_matches_evm() public {
        uint256 stdAsU256 = uint256(bytes32(matrix.runStdSha256()));
        assertEq(stdAsU256, matrix.runEvmSha256());
        assertEq(stdAsU256, uint256(bytes32(ABC_SHA256)));
    }
}
