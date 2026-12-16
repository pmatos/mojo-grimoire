def main():
    var xs: List[List[Int]] = [[1, 2]]
    var a: List[Int] = [7]
    xs._unchecked_grow(3, a)
    xs[1].append(6)
    print(xs, a)
