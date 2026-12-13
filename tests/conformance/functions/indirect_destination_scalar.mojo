# #1272: a scalar result is not built in the destination (D-0002).
def take(var cs: List[Int]) -> Int:
    return len(cs)


def main():
    var cs: List[Int] = [1]
    var h = take
    cs[0] = h(cs^)
    print(1)
