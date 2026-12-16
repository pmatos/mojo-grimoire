def main():
    var xs: List[Int] = [1, 2, 3]
    xs.clear()
    var ys = xs.copy()
    print(xs.capacity(), ys.capacity())
