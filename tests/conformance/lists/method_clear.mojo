def main():
    var xs: List[Int] = [1, 2, 3]
    xs.clear()
    print(len(xs), xs.__bool__())
    xs.clear()
    xs.append(3)
    print(len(xs), xs[0])
