def main():
    var xs: List[Int] = [1, 2, 3]
    xs.reserve(4)
    print(xs.capacity(), xs.byte_length())
    xs.reserve(2)
    print(xs.capacity())
