def mk() -> List[Int]:
    return [1]


def main():
    var xs: List[Int] = [1]
    print(len(mk() or xs))
