def main():
    var i = 0
    var t = 0
    while i < 10:
        i += 1
        if i % 3 == 0:
            t += 100
        elif i == 8:
            break
        else:
            continue
        print(i, t)
    print("end", i, t)
