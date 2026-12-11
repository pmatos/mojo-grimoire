def main():
    var xs: List[Int] = [1, 2]
    ref r = xs.unsafe_get(0)
    xs.append(3)
    print(r)
