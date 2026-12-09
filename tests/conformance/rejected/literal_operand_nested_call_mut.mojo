def bump_element(mut v: Array[List[Int], 1]) -> List[Int]:
    return v[0].copy()


def main():
    var v: Array[List[Int], 1] = [[1]]
    var q: List[List[Int]] = [[v[0][0]], bump_element(v)]
    print(q)
