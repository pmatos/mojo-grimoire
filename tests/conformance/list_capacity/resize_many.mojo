def main():
    var xs: List[Int] = [1, 2, 3]
    xs.resize(10, 7)
    print(xs.capacity())
