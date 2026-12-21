def main() raises:
    var xs: List[Int] = [9, 1, 2, 3]
    print(xs.count(value=9), xs.index(value=3), xs.pop(i=0))
    xs.extend(other=[5])
    print(xs, xs.__getitem__(idx=1), xs.unsafe_get(idx=2))
    xs.resize(fill=4, length=6)
    print(xs)
