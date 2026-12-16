def main():
    var xs: List[Int] = [1, 2, 3]
    xs.capacity()
    xs.reserve(4)
    print(len(xs), xs.capacity(), xs.byte_length())
