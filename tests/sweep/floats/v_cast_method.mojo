def main():
    var x = Float64(2.75)
    print(x.cast[DType.int8](), x.cast[DType.float16](), Int8(-3).cast[DType.float32]())
