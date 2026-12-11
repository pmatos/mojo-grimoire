def main():
    var ls: List[List[Int]] = [[1], [2]]
    ref r = ls^.__getitem__(0)
    r.append(5)
    print(len(ls[0]))
