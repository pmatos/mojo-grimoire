def find(xs: List[Int]) raises -> Int:
    return xs.index(4)


def main():
    var xs: List[Int] = []
    try:
        print(find(xs))
    except err:
        print(err)
    finally:
        print(len(xs))
