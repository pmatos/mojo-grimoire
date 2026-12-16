def main():
    var xs: List[Int] = [1, 2, 3]
    xs.resize(5, 1)
    print(xs.capacity())
    xs.resize(4, 9)
    print(xs.capacity())
    xs.clear()
    print(xs.capacity())
