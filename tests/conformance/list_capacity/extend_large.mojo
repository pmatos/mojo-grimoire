def main():
    var xs: List[Int] = [1, 2, 3]
    xs.extend([1, 2, 3, 4, 5, 6, 7, 8, 9, 10])
    print(xs.capacity())
