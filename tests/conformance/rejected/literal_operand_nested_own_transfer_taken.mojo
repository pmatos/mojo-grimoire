def take_list(var b: List[Int]) -> List[Int]:
    return b.copy()


def show(q: List[List[Int]], n: List[Int]):
    print(q, n)


def main():
    var b: List[Int] = [1]
    show([[b[0]], b^], take_list(b^))
