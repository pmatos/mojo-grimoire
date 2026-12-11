def never_taken() -> Bool:
    return False


def check(var xs: List[Int]) -> Bool:
    print("check", len(xs))
    return len(xs) > 0


def main():
    var xs: List[Int] = [1, 2]
    var i = 0
    while check(xs^):
        if never_taken(): continue
        i += 1
    print(i)
