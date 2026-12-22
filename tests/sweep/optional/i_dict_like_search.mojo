def find(xs: List[Tuple[Int, String]], k: Int) -> Optional[String]:
    for p in xs:
        if p[0] == k:
            return p[1]
    return None


def main():
    var xs: List[Tuple[Int, String]] = [(1, String("a")), (2, String("b"))]
    print(find(xs, 2), find(xs, 3))
