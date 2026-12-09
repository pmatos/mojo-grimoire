def take_list(var b: List[Int]) -> List[Int]:
    return b.copy()


def main():
    var b: List[Int] = [1]
    var q: List[List[Int]] = [[b[0]], take_list(b^)]
    print(q)
