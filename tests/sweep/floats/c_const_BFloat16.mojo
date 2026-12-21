def main():
    print(BFloat16(1.5) + BFloat16(2.25), BFloat16(1.0) / BFloat16(4.0), BFloat16(7.5) // BFloat16(2.0), BFloat16(-7.5) % BFloat16(2.0))
    print(BFloat16(1.0) < BFloat16(2.0), -BFloat16(0.0), BFloat16(2.0) ** 3)
