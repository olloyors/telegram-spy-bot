import { defineRailway, project, service } from "railway/iac";

export default defineRailway(() => {
  const app = service("telegram-spy-bot", {
    start: "python spy_bot.py",
  });

  return project("telegram-spy-bot", { resources: [app] });
});
