def grow(mut cs: List[List[Int]]) -> List[Int]:
    cs.append([0])
    return [len(cs)]


def main():
    var h = grow
    var cs: List[List[Int]] = [[1]]
    cs[0] = h(cs)
    print(cs[0][0])
