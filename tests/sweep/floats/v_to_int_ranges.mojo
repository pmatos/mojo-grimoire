def main():
    print(Int8(Float64(127.99)), Int8(Float64(-128.99)), UInt8(Float64(255.99)), UInt8(Float64(-0.99)))
    print(Int16(Float32(-32768.5)), UInt32(Float16(65504.0)), Int(BFloat16(-3.75)))
