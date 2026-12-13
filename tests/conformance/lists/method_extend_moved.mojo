def main():
    var xs: List[Int] = [1]
    var ys: List[Int] = [4]
    xs.extend(ys^)
    print(len(ys))
