def main():
    var i = 0
    while i < 3:
        i += 1
        var j = 0
        while j < 3:
            j += 1
            if j == i:
                continue
            if j > i:
                break
            print(i, j)
        if i == 2:
            continue
        print("outer", i)
