def main():
    var xs: List[Int] = [1, 2]
    _ = xs.__len__()
    _ = xs.count(1)
    _ = xs.__getitem__(0)
    _ = xs.clear()
    print(len(xs))
