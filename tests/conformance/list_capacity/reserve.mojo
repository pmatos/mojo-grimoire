def main():
    var xs: List[Int] = [1, 2]
    xs.reserve(100)
    print(len(xs), xs.capacity())
    xs.reserve(-1)
    print(xs.capacity())
