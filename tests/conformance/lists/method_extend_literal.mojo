def main():
    var xs: List[Int] = [1]
    xs.extend([4, 5])
    xs.extend([])
    print(len(xs), xs[1], xs[2])
