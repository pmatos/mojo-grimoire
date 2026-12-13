def main():
    var xs: List[Int] = [1, 2]
    xs^.__deinit__()
    print(len(xs))
