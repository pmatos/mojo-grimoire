def main():
    var xs: List[Int] = [1]
    xs.extend(xs.copy())
    print(len(xs), xs[1])
