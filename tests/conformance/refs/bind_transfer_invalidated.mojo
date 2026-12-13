def main():
    var p: List[Int] = [4]
    ref r = p^
    ref q = r[0]
    p.append(8)
    print(q)
