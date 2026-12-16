def main():
    var xs: List[Int] = [1, 2, 3]
    var a: Array[Int, 2] = [4, 5]
    xs.extend(a)
    print(xs.capacity(), xs)
