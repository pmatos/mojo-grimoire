def main():
    print(Float32(-1e-45), Float8_e4m3fn(-0.001), Float8_e4m3fnuz(-0.0007))
    print(Float8_e4m3fn(0.0009765625), Float8_e4m3fn(0.0009765626))
    print(Float16(70000.0), Float8_e4m3fn(700.0))
    print(Float32(16777217.0), Float16(2049.0), BFloat16(257.0))
