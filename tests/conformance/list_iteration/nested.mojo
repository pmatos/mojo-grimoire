def main():
    var xs: List[Int] = [1, 2, 3]
    for a in xs:
        for b in xs.__reversed__():
            if b == 2: continue
            print(a, b)
        if a == 2: break
